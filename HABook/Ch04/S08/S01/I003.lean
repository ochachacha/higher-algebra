module

public import HASpec.Ch04.S08.S01.I003
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherToposTheory.Chapter3.MarkedMappingOverPoint
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# The ambient projection for HA 4.8.1.3

The mapping spaces of the specified category of operators split over the
pointed map of indexing sets. Each component is a product of sharp marked
mapping spaces with naturally marked quasicategories as targets. This gives
the Kan lifting property of the enriched projection and the inner lifting
property of its nerve.
-/

open CategoryTheory EnrichedCategory HigherAlgebra HigherToposTheory
  HomotopicalAlgebra Limits MonoidalCategory Opposite SSet SSet.modelCategoryQuillen
open CartesianMonoidalCategory (fst snd lift)
open HigherToposTheory.MarkedSSet
open scoped Simplicial

universe u

namespace HABook

open HASpec.ColimitCategoriesFibrationOp

noncomputable section

private def prodSharpIso (X : MarkedSSet.{u + 1}) (K : SSet.{u + 1}) :
    prodSharp X K ≅ X ⊗ sharp.obj K where
  hom := ⟨𝟙 _, fun {e} he ↦ ⟨by
    change (e ≫ 𝟙 _) ≫ CartesianMonoidalCategory.fst X.obj K ∈ X.marked
    rw [Category.comp_id]
    exact he, trivial⟩⟩
  inv := ⟨𝟙 _, fun {e} he ↦ by
    change e ≫ 𝟙 _ ∈ (prodSharp X K).marked
    rw [Category.comp_id]
    exact he.1⟩
  hom_inv_id := MarkedSSet.hom_ext (Category.comp_id _)
  inv_hom_id := MarkedSSet.hom_ext (Category.comp_id _)

private theorem prodSharpIso_reindex (X : MarkedSSet.{u + 1}) {m n : SimplexCategoryᵒᵖ}
    (s : m ⟶ n) :
    reindex X s ≫ (prodSharpIso X (stdSimplex.obj m.unop)).hom =
      (prodSharpIso X (stdSimplex.obj n.unop)).hom ≫ X ◁ sharp.map (stdSimplex.map s.unop) := by
  apply MarkedSSet.hom_ext
  change (reindex X s).hom ≫ 𝟙 _ =
    𝟙 _ ≫ (X ◁ sharp.map (stdSimplex.map s.unop)).hom
  rw [Category.comp_id, Category.id_comp]
  rfl

private def sharpSimplexEquiv (X Y : MarkedSSet.{u + 1}) (n : SimplexCategoryᵒᵖ) :
    ((X.sharpMap Y : SSet.{u + 1}).obj n) ≃ (prodSharp X (stdSimplex.obj n.unop) ⟶ Y) :=
  SSet.yonedaEquiv.symm.trans
    ((sharpMapHomEquiv X Y (stdSimplex.obj n.unop)).trans
      {
        toFun := fun f ↦ (prodSharpIso X (stdSimplex.obj n.unop)).hom ≫ f
        invFun := fun f ↦ (prodSharpIso X (stdSimplex.obj n.unop)).inv ≫ f
        left_inv := fun f ↦ by simp
        right_inv := fun f ↦ by simp })

private theorem sharpSimplexEquiv_reindex (X Y : MarkedSSet.{u + 1}) {m n : SimplexCategoryᵒᵖ}
    (s : m ⟶ n) (x : (X.sharpMap Y : SSet.{u + 1}).obj m) :
    sharpSimplexEquiv X Y n ((X.sharpMap Y : SSet.{u + 1}).map s x) =
      reindex X s ≫ sharpSimplexEquiv X Y m x := by
  have hYoneda :
      SSet.yonedaEquiv.symm ((X.sharpMap Y : SSet.{u + 1}).map s x) =
        stdSimplex.map s.unop ≫ SSet.yonedaEquiv.symm x := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, ← SSet.yonedaEquiv_naturality, Equiv.apply_symm_apply]
    rfl
  simp only [sharpSimplexEquiv, Equiv.trans_apply]
  rw [hYoneda, sharpMapHomEquiv_comp]
  change (prodSharpIso X (stdSimplex.obj n.unop)).hom ≫
      (X ◁ sharp.map (stdSimplex.map s.unop) ≫ _) = reindex X s ≫
      ((prodSharpIso X (stdSimplex.obj m.unop)).hom ≫ _)
  rw [← Category.assoc, ← prodSharpIso_reindex X s, Category.assoc]

private abbrev operation (A B : Obj.{u}) (α : A.1 ⟶ B.1)
    (j : ULift.{u + 1} (Fin B.1.arity)) : SSet.{u + 1} :=
  (prodMarked A α j).sharpMap (smallQuasicategoryMarkedValue (B.2 j))

private theorem operation_kanComplex (A B : Obj.{u}) (α : A.1 ⟶ B.1)
    (j : ULift.{u + 1} (Fin B.1.arity)) : (operation A B α j).KanComplex := by
  let C := SSet.uliftFunctor.{u + 1, u}.obj (B.2 j).1
  let : C.Quasicategory :=
    (LeanFormalizations.Quasicategories.quasicategory_ulift_iff (B.2 j).1).2 (B.2 j).2
  let : (naturalQuasicategory C).obj.Quasicategory := ‹C.Quasicategory›
  change ((prodMarked A α j).sharpMap (naturalQuasicategory C) : SSet.{u + 1}).KanComplex
  rw [eq_equivalenceMarking (naturalQuasicategory C) mem_naturalQuasicategory_marked_iff]
  exact kanComplex_sharpMap_equivalenceMarking _ C

private def packOperation {A B : Obj.{u}} (α : A.1 ⟶ B.1)
    {d : SimplexCategoryᵒᵖ} (x : ∀ j, (operation A B α j).obj d) :
    (homSpace A B).obj d :=
  ⟨α, fun j ↦ sharpSimplexEquiv _ _ d (x j)⟩

private theorem packOperation_injective {A B : Obj.{u}} (α : A.1 ⟶ B.1)
    (d : SimplexCategoryᵒᵖ) : Function.Injective (packOperation (A := A) (B := B) α (d := d)) := by
  intro x y h
  have hs := Sigma.mk.inj_iff.mp h
  exact funext fun j ↦ (sharpSimplexEquiv _ _ d).injective (congrFun (eq_of_heq hs.2) j)

private theorem packOperation_map {A B : Obj.{u}} (α : A.1 ⟶ B.1)
    {d e : SimplexCategoryᵒᵖ} (s : d ⟶ e) (x : ∀ j, (operation A B α j).obj d) :
    (homSpace A B).map s (packOperation α x) =
      packOperation α (fun j ↦ (operation A B α j).map s (x j)) :=
  congrArg (Sigma.mk α) (funext fun j ↦ (sharpSimplexEquiv_reindex _ _ s (x j)).symm)

private def unpackOperation {A B : Obj.{u}} {α : A.1 ⟶ B.1} {d : SimplexCategoryᵒᵖ}
    (x : (homSpace A B).obj d) (h : x.1 = α) : ∀ j, (operation A B α j).obj d := by
  subst α
  exact fun j ↦ (sharpSimplexEquiv _ _ d).symm (x.2 j)

private theorem packOperation_unpackOperation {A B : Obj.{u}} {α : A.1 ⟶ B.1}
    {d : SimplexCategoryᵒᵖ} (x : (homSpace A B).obj d) (h : x.1 = α) :
    packOperation α (unpackOperation x h) = x := by
  subst α
  exact (congrArg (Sigma.mk x.1) (funext fun j ↦ (sharpSimplexEquiv _ _ d).apply_symm_apply _)).trans
    (Sigma.eta x)

private theorem forget_fibration (A B : Obj.{u}) : Fibration (forget.map A B) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ i hi
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨k⟩⟩ := hi
  apply HasLiftingProperty.mk
  intro a b sq
  let α : A.1 ⟶ B.1 := SSet.yonedaEquiv b
  have hb (d : SimplexCategoryᵒᵖ) (t : (Δ[n + 1] : SSet.{u + 1}).obj d) :
      b.app d t = α := by
    have h := SSet.yonedaEquiv_symm_app (m := d.unop) (SSet.yonedaEquiv b) t
    rw [Equiv.symm_apply_apply] at h
    exact h.trans (discreteSimplicialHom_restrict (C := Cat.of HigherAlgebra.FinitePointed.{u + 1})
      (x := forget.obj A) (y := forget.obj B) (stdSimplex.objEquiv t).op α)
  have ha (d : SimplexCategoryᵒᵖ) (t : (Λ[n + 1, k] : SSet.{u + 1}).obj d) :
      (a.app d t).1 = α := by
    exact (congrArg (fun f ↦ f.app d t) sq.w).trans (hb d ((horn (n + 1) k).ι.app d t))
  let aCoord (j : ULift.{u + 1} (Fin B.1.arity)) :
      (Λ[n + 1, k] : SSet.{u + 1}) ⟶ operation A B α j :=
    { app d := ↾fun t ↦ unpackOperation (a.app d t) (ha d t) j
      naturality d e h := ConcreteCategory.hom_ext _ _ fun t ↦ by
        have hcomp : (fun j ↦ unpackOperation (a.app e ((horn (n + 1) k).toSSet.map h t))
              (ha e _) j) = fun j ↦ (operation A B α j).map h (unpackOperation (a.app d t) (ha d t) j) := by
          apply packOperation_injective α e
          exact (packOperation_unpackOperation _ _).trans ((NatTrans.naturality_apply a h t).trans
            ((congrArg (fun x ↦ (homSpace A B).map h x)
              (packOperation_unpackOperation (a.app d t) (ha d t)).symm).trans
                (packOperation_map α h _)))
        exact congrFun hcomp j }
  have extend (j : ULift.{u + 1} (Fin B.1.arity)) :
      ∃ a' : (Δ[n + 1] : SSet.{u + 1}) ⟶ operation A B α j, (horn (n + 1) k).ι ≫ a' = aCoord j := by
    let := operation_kanComplex A B α j
    obtain ⟨a', h⟩ := KanComplex.hornFilling (aCoord j)
    exact ⟨a', h.symm⟩
  choose a' ha' using extend
  let l : (Δ[n + 1] : SSet.{u + 1}) ⟶ homSpace A B :=
    { app d := ↾fun t ↦ packOperation α (fun j ↦ (a' j).app d t)
      naturality d e h := ConcreteCategory.hom_ext _ _ fun t ↦
        (congrArg (packOperation α) (funext fun j ↦ NatTrans.naturality_apply (a' j) h t)).trans
          (packOperation_map α h _).symm }
  refine ⟨⟨l, ?_, ?_⟩⟩
  · apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro t
    change packOperation α (fun j ↦ (a' j).app d ((horn (n + 1) k).ι.app d t)) = a.app d t
    have h : (fun j ↦ (a' j).app d ((horn (n + 1) k).ι.app d t)) =
        unpackOperation (a.app d t) (ha d t) :=
      funext fun j ↦ congrArg (fun f ↦ f.app d t) (ha' j)
    exact (congrArg (packOperation α) h).trans (packOperation_unpackOperation _ _)
  · exact NatTrans.ext (funext fun d ↦ ConcreteCategory.hom_ext _ _ fun t ↦ (hb d t).symm)

private theorem piCat_innerFibration : SSet.InnerFibration (piCat.{u}) := by
  apply (SSet.innerFibration_iff _).2
  exact SSet.innerFibrations.comp_mem _ _
    ((SSet.innerFibration_iff _).1 (simplicialNerveMap_innerFibration forget forget_fibration))
    (SSet.innerFibrations.of_isIso (discreteSimplicialNerveIso HigherAlgebra.FinitePointed.{u + 1}).inv)

open LeanFormalizations.Quasicategories.RightMappingComparison in
private theorem discreteNerveEdge_equiv {C : Type (u + 1)} [SmallCategory C] {x y : C}
    (f : x ⟶ y) :
    ∃ e : CoherentNerveEdge (C := discreteSimplicialCategory (Cat.of C)) x y,
      e.val = SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫
          (discreteSimplicialNerveIso C).hom ∧ coherentNerveEdgeEquiv (C := discreteSimplicialCategory (Cat.of C)) x y e = f := by
  let g : (Δ[1] : SSet.{u + 1}) ⟶ simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C)) :=
    SSet.yonedaEquiv.symm (ComposableArrows.mk₁ f) ≫ (discreteSimplicialNerveIso C).hom
  have hg : SSet.yonedaEquiv g = discreteNerveChain (ComposableArrows.mk₁ f) := by
    exact (SSet.yonedaEquiv_comp _ _).trans
      ((congrArg ((discreteSimplicialNerveIso C).hom.app _)
        (SSet.yonedaEquiv.apply_symm_apply (ComposableArrows.mk₁ f))).trans
        (congrArg (fun k ↦ k.app (op ⦋1⦌) (ComposableArrows.mk₁ f))
          (discreteSimplicialNerveIso_hom C)))
  have h0 : (SSet.yonedaEquiv g).obj coherentIntervalSource = x := by rw [hg]; rfl
  have h1 : (SSet.yonedaEquiv g).obj coherentIntervalTarget = y := by rw [hg]; rfl
  let e : CoherentNerveEdge (C := discreteSimplicialCategory (Cat.of C)) x y :=
    ⟨g, (coherentNerveEdge_source g).trans h0, (coherentNerveEdge_target g).trans h1⟩
  refine ⟨e, rfl, ?_⟩
  refine (coherentNerveEdgeEquiv_apply e).trans ?_
  change SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫
    homMap (SSet.yonedaEquiv g) h0 h1) = f
  have eval (F : (simplicialNerveFunctor.obj (discreteSimplicialCategory (Cat.of C))) _⦋1⦌)
      (hF : F = discreteNerveChain (ComposableArrows.mk₁ f))
      (h0 : F.obj coherentIntervalSource = x) (h1 : F.obj coherentIntervalTarget = y) :
      SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫ homMap F h0 h1) = f := by
    subst F
    rfl
  exact eval (SSet.yonedaEquiv g) hg h0 h1

/-- The ambient projection reads the actual finite pointed map of the decoded operator edge. -/
private theorem piCat_coherentNerveEdge {A B : Obj.{u}}
    (e : CoherentNerveEdge (C := catOpSimp.{u}) A B) :
    e.val ≫ piCat.{u} = SSet.yonedaEquiv.symm
      (ComposableArrows.mk₁ (coherentNerveEdgeEquiv (C := catOpSimp.{u}) A B e).1) := by
  obtain ⟨f, hf, hpoint⟩ := discreteNerveEdge_equiv (coherentNerveEdgeEquiv (C := catOpSimp.{u}) A B e).1
  have he : e.map forget = f := by
    refine (coherentNerveEdgeEquiv (C := discreteSimplicialCategory (Cat.of FinitePointed.{u + 1})) (forget.obj A) (forget.obj B)).injective ?_
    exact (coherentNerveEdgeEquiv_naturality forget e).trans hpoint.symm
  refine (Category.assoc e.val (simplicialNerveFunctor.map forget) _).symm.trans ?_
  exact (congrArg (fun g ↦ g ≫ (discreteSimplicialNerveIso FinitePointed.{u + 1}).inv)
    ((congrArg Subtype.val he).trans hf)).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun k ↦ _ ≫ k) (Iso.hom_inv_id (discreteSimplicialNerveIso _))).trans
          (Category.comp_id _)))

/-- The inclusion of a subcomplex detected by its vertices and edges is an inner fibration
once the permitted edges are closed under taking the long edge of a composition triangle. -/
private theorem innerFibration_of_vertices_edges {X : SSet.{u}} (M : X.Subcomplex)
    (detect : ∀ (n : ℕ) (l : (Δ[n] : SSet.{u}) ⟶ X),
      (∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[n], SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋0⦌)) →
      (∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n], SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋1⦌)) →
      SSet.yonedaEquiv l ∈ M.obj (op ⦋n⦌))
    (comp : ∀ l : (Δ[2] : SSet.{u}) ⟶ X,
      SSet.yonedaEquiv (stdSimplex.δ 2 ≫ l) ∈ M.obj (op ⦋1⦌) →
      SSet.yonedaEquiv (stdSimplex.δ 0 ≫ l) ∈ M.obj (op ⦋1⦌) →
      SSet.yonedaEquiv (stdSimplex.δ 1 ≫ l) ∈ M.obj (op ⦋1⦌)) :
    SSet.InnerFibration M.ι := by
  refine ⟨fun _ _ j hj ↦ ?_⟩
  obtain @⟨n, i, h0, hn⟩ := hj
  refine ⟨fun {d l} sq ↦ ?_⟩
  have cover {r : ℕ} (a : (Δ[r] : SSet.{u}) ⟶ Δ[n + 2])
      (ha : Subcomplex.range a ≤ horn (n + 2) i) :
      SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋r⦌) := by
    rw [← Subcomplex.lift_ι a ha, Category.assoc, ← sq.w, ← Category.assoc,
      ← Subcomplex.yonedaEquiv_coe]
    exact (SSet.yonedaEquiv (Subcomplex.lift a ha ≫ d)).property
  have smallCover {r : ℕ} (hr : r + 1 < n + 2)
      (a : (Δ[r] : SSet.{u}) ⟶ Δ[n + 2]) :
      SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋r⦌) := by
    apply cover a
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, horn_obj_eq_univ i r hr]
    trivial
  have faces : ∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n + 2],
      SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋1⦌) := by
    intro a
    cases n with
    | zero =>
        have hi : i = 1 := by
          have hpos : 0 < i.val := h0
          have hlt : i.val < 2 := hn
          apply Fin.ext
          change i.val = 1
          omega
        subst i
        have side (j : Fin 3) (hj : j ≠ 1) :
            SSet.yonedaEquiv (stdSimplex.δ j ≫ l) ∈ M.obj (op ⦋1⦌) := by
          rw [← horn.ι_ι 1 j hj, Category.assoc, ← sq.w, ← Category.assoc,
            ← Subcomplex.yonedaEquiv_coe]
          exact (SSet.yonedaEquiv (horn.ι 1 j hj ≫ d)).property
        rcases stdSimplex_two_edge_cases a with h | rfl | rfl | rfl
        · rw [stdSimplex_edge_eq_of_apply_eq a h, Category.assoc, Category.assoc]
          rw [stdSimplex.yonedaEquiv_σ_comp]
          exact M.map _ (smallCover (by decide) (stdSimplex.δ 0 ≫ a))
        · exact side 0 (by decide)
        · exact comp l (side 2 (by decide)) (side 0 (by decide))
        · exact side 2 (by decide)
    | succ n =>
        exact smallCover (by omega) a
  let hl := detect _ l (smallCover (by omega)) faces
  have hRange : Subcomplex.range l ≤ M := by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff]
    exact hl
  refine ⟨⟨Subcomplex.lift l hRange, ?_, Subcomplex.lift_ι _ _⟩⟩
  rw [← cancel_mono M.ι, Category.assoc, Subcomplex.lift_ι]
  exact sq.w.symm

/-- The projection on a fiber over a point of the second base factor, as used in HA 4.8.1.4. -/
private theorem pointFiber_isCocartesianFibration {X S B : SSet.{u}}
    (p : X ⟶ S ⊗ B) (b : (Δ[0] : SSet.{u}) ⟶ B) (hp : IsCocartesianFibration p) :
    IsCocartesianFibration (pullback.fst (p ≫ snd S B) b ≫ p ≫ fst S B) := by
  let toPoint := stdSimplex.isTerminalObj₀.from S
  let bottom : S ⟶ S ⊗ B := lift (𝟙 S) (toPoint ≫ b)
  have bot : IsPullback bottom toPoint (snd S B) b := by
    refine IsPullback.of_isLimit' ⟨by simp [bottom]⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun s ↦ s.fst ≫ fst S B) ?_ ?_ ?_
    · intro s
      have h : s.fst ≫ fst S B ≫ toPoint = s.snd :=
        stdSimplex.isTerminalObj₀.hom_ext _ _
      apply CartesianMonoidalCategory.hom_ext
      · simp [bottom]
      · simpa [bottom, Category.assoc, ← h] using s.condition.symm
    · intro s
      exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · intro s m hm _
      simpa [bottom, Category.assoc] using congrArg (fun f ↦ f ≫ fst S B) hm
  have original := IsPullback.of_hasPullback (p ≫ snd S B) b
  have v : (pullback.fst (p ≫ snd S B) b ≫ p ≫ fst S B) ≫ toPoint =
      pullback.snd (p ≫ snd S B) b := stdSimplex.isTerminalObj₀.hom_ext _ _
  have rect : IsPullback (pullback.fst (p ≫ snd S B) b)
      ((pullback.fst (p ≫ snd S B) b ≫ p ≫ fst S B) ≫ toPoint) (p ≫ snd S B) b := v ▸ original
  apply isCocartesianFibration_of_isPullback
    (q := pullback.fst (p ≫ snd S B) b) (g := bottom) (p := p) ?_ hp
  refine rect.of_bot ?_ bot
  apply CartesianMonoidalCategory.hom_ext
  · simp [bottom, Category.assoc]
  · simp only [Category.assoc, bottom, CartesianMonoidalCategory.lift_snd]
    calc
      _ = pullback.snd (p ≫ snd S B) b ≫ b := original.w
      _ = _ := by rw [← v]; simp only [Category.assoc]

end

end HABook
