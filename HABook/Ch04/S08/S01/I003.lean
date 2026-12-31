module

public import HASpec.Ch04.S08.S01.I003
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import HigherToposTheory.Chapter5.LocallySmallYoneda
import HigherToposTheory.Chapter1.CoherentTriangleHom
import HigherToposTheory.Chapter2.QuasicategoryKanCriterion
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherToposTheory.Chapter1.SimplicialNerveFibrations
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherToposTheory.Chapter3.MarkedMappingOverPoint
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter2.LocallyCartesianFibrations
import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# Inner lifting for the projection in HA 4.8.1.3

The mapping spaces of the specified category of operators split over the
pointed map of indexing sets. Each component is a product of sharp marked
mapping spaces with naturally marked quasicategories as targets. This gives
the Kan lifting property of the enriched projection and the inner lifting
property of its nerve. The direct edge in a coherent triangle is joined
to the strict composite by a path in the sharp mapping space. Restricting
this path to each slice transfers separate colimit preservation.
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
    (E : ((Δ[1] : SSet.{u}) ⟶ X) → Prop)
    (edge : ∀ e, SSet.yonedaEquiv e ∈ M.obj (op ⦋1⦌) → E e)
    (detect : ∀ (n : ℕ) (l : (Δ[n] : SSet.{u}) ⟶ X),
      (∀ a : (Δ[0] : SSet.{u}) ⟶ Δ[n], SSet.yonedaEquiv (a ≫ l) ∈ M.obj (op ⦋0⦌)) →
      (∀ a : (Δ[1] : SSet.{u}) ⟶ Δ[n], E (a ≫ l)) →
      SSet.yonedaEquiv l ∈ M.obj (op ⦋n⦌))
    (comp : ∀ l : (Δ[2] : SSet.{u}) ⟶ X,
      E (stdSimplex.δ 2 ≫ l) →
      E (stdSimplex.δ 0 ≫ l) →
      E (stdSimplex.δ 1 ≫ l)) :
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
      E (a ≫ l) := by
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
            E (stdSimplex.δ j ≫ l) := by
          apply edge
          rw [← horn.ι_ι 1 j hj, Category.assoc, ← sq.w, ← Category.assoc,
            ← Subcomplex.yonedaEquiv_coe]
          exact (SSet.yonedaEquiv (horn.ι 1 j hj ≫ d)).property
        rcases stdSimplex_two_edge_cases a with h | rfl | rfl | rfl
        · apply edge
          rw [stdSimplex_edge_eq_of_apply_eq a h, Category.assoc, Category.assoc]
          rw [stdSimplex.yonedaEquiv_σ_comp]
          exact M.map _ (smallCover (by decide) (stdSimplex.δ 0 ≫ a))
        · exact side 0 (by decide)
        · exact comp l (side 2 (by decide)) (side 0 (by decide))
        · exact side 2 (by decide)
    | succ n =>
        exact edge _ (smallCover (by omega) a)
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

private def Separate (K : Set SSet.{u}) {A B : Obj.{u}} (f : (homSpace A B) _⦋0⦌) : Prop :=
  ∀ j, ∀ i : Fiber f.1 j, ∀ x, PreservesColimitsIndexedBy (fun L ↦ L ∈ K)
    (sliceFunctor f j i x)

private abbrev joinFiber {A B C : FinitePointed.{u + 1}} {α : A ⟶ B} {β : B ⟶ C}
    {k : ULift.{u + 1} (Fin C.arity)} (j : Fiber β k) (i : Fiber α j.1) :
    Fiber (α ≫ β) k := ⟨i.1, (congrArg β.toFun i.2).trans j.2⟩

private theorem joinFiber_ne {A B C : FinitePointed.{u + 1}} {α : A ⟶ B} {β : B ⟶ C}
    {k : ULift.{u + 1} (Fin C.arity)} {j j' : Fiber β k} (h : j ≠ j')
    (i : Fiber α j.1) (i' : Fiber α j'.1) :
    joinFiber j i ≠ joinFiber j' i' := by
  intro e
  have he : i.1 = i'.1 := congrArg Subtype.val e
  exact h (Subtype.ext (Option.some.inj (i.2.symm.trans
    ((congrArg (fun a ↦ α.toFun (some a)) he).trans i'.2))))

private theorem separate_comp_at {K L : Set SSet.{u}} {A B C : Obj.{u}}
    {f : (homSpace A B) _⦋0⦌} {g : (homSpace B C) _⦋0⦌}
    (hf : Separate K f) (hg : Separate L g) (hKL : K ⊆ L)
    (k : ULift.{u + 1} (Fin C.1.arity)) (j : Fiber g.1 k) (i : Fiber f.1 j.1)
    (x : ∀ a : Fiber (f.1 ≫ g.1) k, a ≠ joinFiber j i → (A.2 a.1).1 _⦋0⦌) :
    PreservesColimitsIndexedBy (fun T ↦ T ∈ K)
      (sliceFunctor ((compMap A B C).app (op ⦋0⦌) (f, g)) k (joinFiber j i) x) := by
  have ptEq {m : SimplexCategoryᵒᵖ} (a b : (Δ[0] : SSet.{u + 1}).obj m) : a = b := by
    apply stdSimplex.objEquiv.injective
    ext r
    exact congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _)
  let y := fun (a : Fiber f.1 j.1) (ha : a ≠ i) ↦
    x (joinFiber j a) (fun e ↦ ha (Subtype.ext (congrArg (fun q : Fiber (f.1 ≫ g.1) k ↦ q.1) e)))
  let pt := fun m ↦ (stdSimplex.isTerminalObj₀.from (Δ[0] : SSet.{u + 1})).app m
    (stdSimplex.objEquiv.symm (m.unop.const ⦋0⦌ 0))
  let z := fun (b : Fiber g.1 k) (hb : b ≠ j) ↦
    ((f.2 b.1).hom.app (op ⦋0⦌)
      (fun a ↦ ULift.up (x (joinFiber b a) (joinFiber_ne hb a i)), pt (op ⦋0⦌))).down
  have he : sliceFunctor ((compMap A B C).app (op ⦋0⦌) (f, g)) k (joinFiber j i) x =
      sliceFunctor f j.1 i y ≫ sliceFunctor g k j z := by
    refine NatTrans.ext (funext fun m ↦ ConcreteCategory.hom_ext _ _ fun σ ↦ ?_)
    apply congrArg ULift.down
    apply congrArg ((g.2 k).hom.app m)
    refine Prod.ext (funext fun b ↦ ?_) (ptEq _ _)
    let v := (sliceIncl ((compMap A B C).app (op ⦋0⦌) (f, g)) k (joinFiber j i) x).app m
      (ULift.up σ)
    change (f.2 b.1).hom.app m (fun a ↦ v.1 (joinFiber b a), v.2) =
      (if h : b = j then ULift.up (h ▸ (sliceFunctor f j.1 i y).app m σ)
       else ULift.up ((B.2 b.1).1.map (m.unop.const ⦋0⦌ 0).op (z b h)))
    have hv (a : Fiber (f.1 ≫ g.1) k) : v.1 a =
        (if h : a = joinFiber j i then ULift.up (h ▸ σ)
         else ULift.up ((A.2 a.1).1.map (m.unop.const ⦋0⦌ 0).op (x a h))) := rfl
    by_cases hb : b = j
    · subst b
      rw [dite_eq_left rfl]
      change _ = (f.2 j.1).hom.app m ((sliceIncl f j.1 i y).app m (ULift.up σ))
      apply congrArg ((f.2 j.1).hom.app m)
      refine Prod.ext (funext fun a ↦ ?_) (ptEq _ _)
      change v.1 (joinFiber j a) =
        (if h : a = i then ULift.up (h ▸ σ)
         else ULift.up ((A.2 a.1).1.map (m.unop.const ⦋0⦌ 0).op (y a h)))
      rw [hv]
      by_cases ha : a = i
      · subst a
        rw [dite_eq_left rfl, dite_eq_left rfl]
      · have hne : joinFiber j a ≠ joinFiber j i :=
          fun e ↦ ha (Subtype.ext (congrArg (fun q : Fiber (f.1 ≫ g.1) k ↦ q.1) e))
        rw [dite_eq_right ha, dite_eq_right hne]
    · rw [dite_eq_right hb]
      let arg : (prodSharp (prodMarked A f.1 b.1) Δ[0]).obj _⦋0⦌ :=
        (fun a ↦ ULift.up (x (joinFiber b a) (joinFiber_ne hb a i)), pt (op ⦋0⦌))
      have hn := NatTrans.naturality_apply (f.2 b.1).hom (m.unop.const ⦋0⦌ 0).op arg
      refine Eq.trans ?_ hn
      apply congrArg ((f.2 b.1).hom.app m)
      refine Prod.ext (funext fun a ↦ ?_) (ptEq _ _)
      rw [hv, dite_eq_right (joinFiber_ne hb a i)]
      rfl
  rw [he]
  exact (hf j.1 i y).comp (fun _ h ↦ hg k j z (hKL h))

private theorem separate_comp {K L : Set SSet.{u}} {A B C : Obj.{u}}
    {f : (homSpace A B) _⦋0⦌} {g : (homSpace B C) _⦋0⦌}
    (hf : Separate K f) (hg : Separate L g) (hKL : K ⊆ L) :
    Separate K ((compMap A B C).app (op ⦋0⦌) (f, g)) := by
  intro k a
  have h : g.1.toFun (f.1.toFun (some a.1)) = some k := a.2
  cases e : f.1.toFun (some a.1) with
  | none =>
    rw [e] at h
    exact absurd (g.1.map_point.symm.trans h) (by cases ·)
  | some b =>
    rw [e] at h
    exact separate_comp_at hf hg hKL k ⟨b, h⟩ ⟨a.1, e⟩

private theorem sharp_vertex_homotopy (X Y : MarkedSSet.{u + 1})
    (h : (X.sharpMap Y : SSet.{u + 1}).KanComplex)
    (e : (X.sharpMap Y : SSet.{u + 1}) _⦋1⦌) :
    let F := fun a ↦ functorSimplicialSetVertexEquiv X.obj Y.obj
      ((sharpMapIncl X Y).app (op ⦋0⦌) a)
    AreHomotopic (F ((X.sharpMap Y : SSet.{u + 1}).δ 0 e))
      (F ((X.sharpMap Y : SSet.{u + 1}).δ 1 e)) := by
  let := ((kanComplex_iff_quasicategory_and_homotopyGroupoid _).1 h).2
  let G := functorSimplicialSetVertexEquiv X.obj Y.obj
  have aux (v w : (functorSimplicialSet X.obj Y.obj) _⦋0⦌)
      (i : HomotopyCategory.mk v ≅ HomotopyCategory.mk w) :
      AreHomotopic (G v) (G w) := by
    unfold AreHomotopic
    rw [show functorSimplicialSetVertexEquiv X.obj Y.obj = G from rfl,
      G.symm_apply_apply, G.symm_apply_apply]
    exact ⟨i⟩
  apply aux
  exact ((SSet.mapHomotopyCategory (sharpMapIncl X Y)).mapIso
    (asIso (SSet.HomotopyCategory.homMk (Edge.mk' e)))).symm

private theorem sharp_vertex_slice {A B : Obj.{u}} {α : A.1 ⟶ B.1}
    (a : ∀ j, (operation A B α j) _⦋0⦌) (j : ULift.{u + 1} (Fin B.1.arity))
    (i : Fiber α j) (x : ∀ b : Fiber α j, b ≠ i → (A.2 b.1).1 _⦋0⦌) :
    let f := packOperation (A := A) (B := B) α a
    let X := prodMarked A α j
    let Y := smallQuasicategoryMarkedValue (B.2 j)
    (SSet.uliftFunctor.{u + 1, u}).map (sliceFunctor f j i x) =
      (sliceIncl f j i x ≫ fst X.obj Δ[0]) ≫
        functorSimplicialSetVertexEquiv X.obj Y.obj ((sharpMapIncl X Y).app (op ⦋0⦌) (a j)) := by
  intro f X Y
  let r := stdSimplex.isTerminalObj₀.uniqueUpToIso
    (CartesianMonoidalCategory.isTerminalTensorUnit (C := SSet.{u + 1}))
  have h : functorSimplicialSetVertexEquiv X.obj Y.obj
      ((sharpMapIncl X Y).app (op ⦋0⦌) (a j)) =
      (ρ_ X.obj).inv ≫ (𝟙 X.obj ⊗ₘ r.inv) ≫ (f.2 j).hom := by
    simp only [functorSimplicialSetVertexEquiv, functorSimplicialSetSimplexEquiv]
    rfl
  erw [h, ← Category.assoc, ← Category.assoc]
  have hs : ((sliceIncl f j i x ≫ fst X.obj Δ[0]) ≫ (ρ_ X.obj).inv) ≫
      (𝟙 X.obj ⊗ₘ r.inv) = sliceIncl f j i x := by
    apply CartesianMonoidalCategory.hom_ext
    · simp
      rfl
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hs]
  rfl

private theorem separate_edge {K : Set SSet.{u}} {A B : Obj.{u}}
    (e : (homSpace A B) _⦋1⦌) (h : Separate K ((homSpace A B).δ 0 e)) :
    Separate K ((homSpace A B).δ 1 e) := by
  obtain ⟨α, a, rfl⟩ : ∃ α, ∃ a : ∀ j, (operation A B α j) _⦋1⦌,
      packOperation α a = e := ⟨e.1, _, packOperation_unpackOperation e rfl⟩
  simp only [SimplicialObject.δ, packOperation_map] at h ⊢
  intro j i x
  let := (B.2 j).2
  refine PreservesColimitsIndexedBy.of_areHomotopic ?_ (h j i x)
  apply areHomotopic_of_uliftFunctor_map
  let b (t : Fin 2) := fun j ↦ (operation A B α j).δ t (a j)
  let X := prodMarked A α j
  let Y := smallQuasicategoryMarkedValue (B.2 j)
  let v (t : Fin 2) := sliceIncl (packOperation (A := A) (B := B) α (b t)) j i x ≫
    fst X.obj Δ[0]
  have eq (a₀ a₁ : ∀ j, (operation A B α j) _⦋0⦌) :
      (sliceIncl (packOperation (A := A) (B := B) α a₀) j i x ≫ fst X.obj Δ[0]) =
      (sliceIncl (packOperation (A := A) (B := B) α a₁) j i x ≫ fst X.obj Δ[0]) := by
    exact NatTrans.ext (funext fun _ ↦ ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)
  let G (t : Fin 2) := functorSimplicialSetVertexEquiv X.obj Y.obj
    ((sharpMapIncl X Y).app (op ⦋0⦌) (b t j))
  have path : AreHomotopic (G 0) (G 1) :=
    sharp_vertex_homotopy X Y (operation_kanComplex A B α j) (a j)
  have path' : AreHomotopic (v 0 ≫ G 0) (v 1 ≫ G 1) := by
    have hv : v 1 = v 0 := eq (b 1) (b 0)
    rw [hv]
    exact path.comp_left (v 0)
  exact (congrArg₂ (fun f g ↦ AreHomotopic f g)
    (sharp_vertex_slice (A := A) (B := B) (α := α) (b 0) j i x)
    (sharp_vertex_slice (A := A) (B := B) (α := α) (b 1) j i x)).mpr path'


private def edgeTest (K : Set SSet.{u}) (e : (Δ[1] : SSet.{u + 1}) ⟶ catOp.{u}) : Prop :=
  Separate K (coherentNerveEdgeEquiv (C := catOpSimp.{u})
    (coherentNerveVertexEquiv catOpSimp (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ e)))
    (coherentNerveVertexEquiv catOpSimp (SSet.yonedaEquiv (stdSimplex.δ 0 ≫ e)))
    ⟨e, rfl, rfl⟩)

open LeanFormalizations.Quasicategories.RightMappingComparison in
private theorem edgeTest_iff (K : Set SSet.{u}) (e : (Δ[1] : SSet.{u + 1}) ⟶ catOp.{u}) :
    edgeTest K e ↔ Separate K
      (((SSet.yonedaEquiv e).map coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide)))) := by
  have aux (A B : catOpSimp.{u}) (ha : (SSet.yonedaEquiv e).obj coherentIntervalSource = A)
      (hb : (SSet.yonedaEquiv e).obj coherentIntervalTarget = B) :
      Separate K (SSet.unitHomEquiv _ (coherentIntervalPathIso.hom ≫
        homMap (SSet.yonedaEquiv e) ha hb)) ↔ Separate K
      (((SSet.yonedaEquiv e).map coherentIntervalSource coherentIntervalTarget).app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide)))) := by
    subst A B
    simp only [homMap, eqToHom_refl, Category.comp_id]
    let : Subsingleton (SimplicialThickening.Path coherentIntervalSource.{u + 1}.as
        coherentIntervalTarget.{u + 1}.as) :=
      SimplicialThickening.Path.subsingleton_of_forall_not_lt fun ⟨i⟩ h₀ h₁ ↦
        (show ∀ i : Fin 2, 0 < i → ¬ i < 1 by decide) i h₀ h₁
    have hp : SSet.unitHomEquiv _ coherentIntervalPathIso.{u + 1}.hom =
        CategoryTheory.nerveEquiv.symm (thickeningEndpointPath
          (⟨0⟩ : ULift.{u + 1} (Fin 2)) ⟨1⟩ (by decide)) :=
      ComposableArrows.ext₀ (Subsingleton.elim _ _)
    rw [← hp]
    rfl
  unfold edgeTest
  rw [coherentNerveEdgeEquiv_apply]
  exact aux _ _ _ _

private theorem faceTest_iff (K : Set SSet.{u}) (l : (Δ[2] : SSet.{u + 1}) ⟶ catOp.{u})
    (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    let φ : ULift.{u + 1} (Fin 2) →o ULift.{u + 1} (Fin 3) := θ.toOrderHom.uliftMap
    edgeTest K (stdSimplex.map θ ≫ l) ↔ Separate K
      (((SSet.yonedaEquiv l).map ⟨φ ⟨0⟩⟩ ⟨φ ⟨1⟩⟩).app (op ⦋0⦌)
        (CategoryTheory.nerveEquiv.symm (thickeningEndpointPath
          (φ ⟨0⟩) (φ ⟨1⟩) (φ.monotone (by decide))))) := by
  intro φ
  rw [edgeTest_iff, ← SSet.yonedaEquiv_naturality,
    ← thickeningFunctor_endpointVertex φ _ _ (by decide)]
  rfl

private theorem edgeTest_triangle {K L : Set SSet.{u}} (l : (Δ[2] : SSet.{u + 1}) ⟶ catOp.{u})
    (hKL : K ⊆ L) (hf : edgeTest K (stdSimplex.δ 2 ≫ l))
    (hg : edgeTest L (stdSimplex.δ 0 ≫ l)) : edgeTest K (stdSimplex.δ 1 ≫ l) := by
  let F : cosimplicialThickening.{u + 1}.obj ⦋2⦌ ⟶ catOpSimp := SSet.yonedaEquiv l
  let a := triangleOrdinalVertex.{u + 1} 0
  let b := triangleOrdinalVertex.{u + 1} 1
  let c := triangleOrdinalVertex.{u + 1} 2
  let p : a ⟶ b := thickeningEndpointPath a.as b.as (by decide)
  let q : b ⟶ c := thickeningEndpointPath b.as c.as (by decide)
  let r : a ⟶ c := thickeningEndpointPath a.as c.as (by decide)
  let e := thickeningTriangleEdge (x := a) (y := b) (z := c) (by decide) (by decide) ≫ F.map a c
  have hs : (homSpace (F.obj a) (F.obj c)).δ 1 (SSet.yonedaEquiv e) =
      (F.map a c).app (op ⦋0⦌) (ComposableArrows.mk₀ r) := by
    refine (stdSimplex.yonedaEquiv_δ_comp e 1).symm.trans ?_
    dsimp only [e]
    erw [thickeningTriangleEdge_source_assoc, SSet.yonedaEquiv_comp,
      thickeningVertexOfPath, Equiv.apply_symm_apply]
  have ht : (homSpace (F.obj a) (F.obj c)).δ 0 (SSet.yonedaEquiv e) =
      (compMap (F.obj a) (F.obj b) (F.obj c)).app (op ⦋0⦌)
        ((F.map a b).app (op ⦋0⦌) (ComposableArrows.mk₀ p),
         (F.map b c).app (op ⦋0⦌) (ComposableArrows.mk₀ q)) := by
    refine (stdSimplex.yonedaEquiv_δ_comp e 0).symm.trans ?_
    dsimp only [e]
    erw [thickeningTriangleEdge_target_assoc, SSet.yonedaEquiv_comp,
      thickeningVertexOfPath, Equiv.apply_symm_apply]
    have hcomp := congrArg (fun m ↦ m.app (op ⦋0⦌)
      (ComposableArrows.mk₀ p, ComposableArrows.mk₀ q)) (F.map_comp a b c)
    exact hcomp
  apply (faceTest_iff K l (SimplexCategory.δ 1)).2
  have h := separate_edge (K := K) (A := F.obj a) (B := F.obj c) (SSet.yonedaEquiv e)
  rw [hs, ht] at h
  apply h
  exact separate_comp ((faceTest_iff K l (SimplexCategory.δ 2)).1 hf)
    ((faceTest_iff L l (SimplexCategory.δ 0)).1 hg) hKL

private abbrev ShapeFamilies := {K : Set SSet.{u} // Small.{u} K}

private def familyEdge (e : (Δ[1] : SSet.{u + 1}) ⟶ catOp.{u} ⊗ nerve ShapeFamilies.{u}) :
    Prop :=
  edgeTest ((SSet.yonedaEquiv (e ≫ snd _ _)).obj 0).1 (e ≫ fst _ _)

private theorem familyEdge_triangle (l : (Δ[2] : SSet.{u + 1}) ⟶
    catOp.{u} ⊗ nerve ShapeFamilies.{u}) (hf : familyEdge (stdSimplex.δ 2 ≫ l))
    (hg : familyEdge (stdSimplex.δ 0 ≫ l)) : familyEdge (stdSimplex.δ 1 ≫ l) := by
  let F := SSet.yonedaEquiv (l ≫ snd _ _)
  have h : (F.obj 0).1 ⊆ (F.obj 1).1 := leOfHom (F.map (homOfLE (by decide : (0 : Fin 3) ≤ 1)))
  simp only [familyEdge, Category.assoc, stdSimplex.yonedaEquiv_δ_comp] at hf hg ⊢
  exact edgeTest_triangle (l ≫ fst _ _) h hf hg

/-- The vertex condition can be arbitrary. The edge condition is exactly the one
in the reviewed subcomplex, including its source family of indexing shapes. -/
private theorem colimitCategories_innerFibration
    (M : (catOp.{u} ⊗ nerve ShapeFamilies.{u}).Subcomplex)
    (V : ((Δ[0] : SSet.{u + 1}) ⟶ catOp.{u} ⊗ nerve ShapeFamilies.{u}) → Prop)
    (mem : ∀ (n : ℕ) (σ : (catOp.{u} ⊗ nerve ShapeFamilies.{u}) _⦋n⦌),
      σ ∈ M.obj (op ⦋n⦌) ↔
        (∀ i : ⦋0⦌ ⟶ ⦋n⦌, V (stdSimplex.map i ≫ SSet.yonedaEquiv.symm σ)) ∧
        (∀ θ : ⦋1⦌ ⟶ ⦋n⦌, familyEdge (stdSimplex.map θ ≫ SSet.yonedaEquiv.symm σ))) :
    SSet.InnerFibration (M.ι ≫ (piCat.{u} ⊗ₘ 𝟙 (nerve ShapeFamilies.{u}))) := by
  let CatOp := catOp.{u}
  let NP := nerve ShapeFamilies.{u}
  have hι : SSet.InnerFibration M.ι := by
    refine innerFibration_of_vertices_edges M familyEdge ?_ ?_ familyEdge_triangle
    · intro e he
      have h := ((mem 1 _).1 he).2 (𝟙 _)
      rwa [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id, Category.id_comp] at h
    · intro n l vertices edges
      rw [mem, Equiv.symm_apply_apply]
      refine ⟨fun i ↦ ?_, fun θ ↦ edges (stdSimplex.map θ)⟩
      have h := ((mem 0 _).1 (vertices (stdSimplex.map i))).1 (𝟙 _)
      rwa [Equiv.symm_apply_apply, CategoryTheory.Functor.map_id, Category.id_comp] at h
  let π := piCat.{u}
  have pb : IsPullback (fst CatOp NP) (π ⊗ₘ 𝟙 NP) π (fst FinitePointed.nerve NP) := by
    refine IsPullback.of_isLimit' ⟨(CartesianMonoidalCategory.tensorHom_fst π (𝟙 NP)).symm⟩ ?_
    refine PullbackCone.IsLimit.mk _ (fun s ↦ lift s.fst (s.snd ≫ snd _ _))
      (fun s ↦ CartesianMonoidalCategory.lift_fst _ _) ?_ ?_
    · intro s
      apply CartesianMonoidalCategory.hom_ext
      · simpa [Category.assoc] using s.condition
      · simp
    · intro _ _ hfst hsnd
      apply CartesianMonoidalCategory.hom_ext
      · simpa using hfst
      · simpa [Category.assoc] using congrArg (fun f ↦ f ≫ snd FinitePointed.nerve NP) hsnd
  refine (SSet.innerFibration_iff _).2 (SSet.innerFibrations.comp_mem _ _ hι.mem ?_)
  exact SSet.innerFibrations.of_isPullback pb HABook.piCat_innerFibration.mem

end

end HABook
