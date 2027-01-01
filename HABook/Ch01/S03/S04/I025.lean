module

public import HASpec.Ch01.S03.S04.I025
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories
import all HigherAlgebra.ModelCategory.RelativeNerveLocalization
import HigherAlgebra.ModelCategory.ReplacementNerves
import HigherAlgebra.Localization.HomotopySections
import HigherAlgebra.Localization.InvertingEdgeClasses
import HigherToposTheory.Chapter1.DiagramModelStructures
import HigherToposTheory.Chapter3.CartesianFibrantCharacterization
import all HigherToposTheory.Chapter4.NerveHomotopyTheorems
import HigherAlgebra.Localization.UniverseLift

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory MonoidalClosed MonoidalCategory
open CartesianMonoidalCategory Opposite SSet MorphismProperty
open HigherAlgebra.ModelCategory HigherToposTheory.MarkedSSet
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe w v u

namespace HABook

private theorem strictEvaluation_isCofibrant {A : Type u} [Category.{v} A]
    [ModelCategory A] (hA : IsCombinatorialModelCategory.{w} A)
    {I : Type w} [SmallCategory I] [ModelCategory (I ⥤ A)]
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hModel : fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A)
    (x : I × CofibrantObject (I ⥤ A)) :
    IsCofibrant
      ((Functor.uncurry.obj (CofibrantObject.ι (C := I ⥤ A)).flip).obj x) := by
  let : IsLocallyPresentable.{w} A := hA.isLocallyPresentable
  let : HasLimitsOfSize.{w, w} A := hasLimitsOfSize_of_isLocallyPresentable
  have hC : cofibrations (I ⥤ A) ≤ injectiveCofibrations I A := by
    rcases hModel with hF | hC
    · rw [← trivialFibrations_llp, trivialFibrations, hF, hW]
      exact projectiveCofibrations_le_injectiveCofibrations
    · exact hC.le
  let : IsCofibrant x.2.obj := x.2.property
  exact isCofibrant_obj_of_diagram hC x.2.obj x.1


private theorem diagramModel_isCombinatorial {A : Type u} [Category.{v} A]
    [ModelCategory A] (hA : IsCombinatorialModelCategory.{w} A)
    {I : Type w} [SmallCategory I] [m : ModelCategory (I ⥤ A)]
    (hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
    (hModel : fibrations (I ⥤ A) = projectiveFibrations I A ∨
      cofibrations (I ⥤ A) = injectiveCofibrations I A) :
    IsCombinatorialModelCategory.{w} (I ⥤ A) := by
  have := hA.isLocallyPresentable
  obtain ⟨G, H, _, _, _, _, hG, hH⟩ := hA.exists_generators
  obtain ⟨P, M, G', H', hG', hH', hLocal, hP, hM⟩ :=
    exists_diagramModelStructures I A G H hG hH
  let := m
  have : IsLocallyPresentable.{w} (I ⥤ A) := hLocal
  rcases hModel with hF | hC
  · have hc : cofibrations (I ⥤ A) = projectiveCofibrations I A := by
      rw [← trivialFibrations_llp, trivialFibrations, hF, hW]
      rfl
    have htc : trivialCofibrations (I ⥤ A) =
        (projectiveFibrations I A).llp := by rw [← fibrations_llp, hF]
    have hPT : letI := P; trivialCofibrations (I ⥤ A) =
        (projectiveFibrations I A).llp := by
      let := P
      rw [← fibrations_llp, hP.2.2.1]
    exact ⟨hLocal, ⟨projectiveGenerators I G, inferInstance, hc.trans
      (hP.1.symm.trans hP.2.2.2.1)⟩,
      ⟨projectiveGenerators I H, inferInstance, htc.trans
        (hPT.symm.trans hP.2.2.2.2)⟩⟩
  · have htc : trivialCofibrations (I ⥤ A) =
        injectiveCofibrations I A ⊓ diagramWeakEquivalences I A := by
      rw [trivialCofibrations, hC, hW]
    have hMT : letI := M; trivialCofibrations (I ⥤ A) =
        injectiveCofibrations I A ⊓ diagramWeakEquivalences I A := by
      let := M
      rw [trivialCofibrations, hM.1, hM.2.1]
    exact ⟨hLocal, ⟨G', hG', hC.trans (hM.1.symm.trans hM.2.2.2.1)⟩,
      ⟨H', hH', htc.trans (hMT.symm.trans hM.2.2.2.2)⟩⟩

private theorem isLocalizationAt_bifibrantRestriction {C : Type u} [Category.{v} C]
    [ModelCategory C] (hC : IsCombinatorialModelCategory.{w} C)
    {E : SSet.{max u v}} [E.Quasicategory] {Q : nerve (CofibrantObject C) ⟶ E}
    (hQ : IsLocalizationAt (fun _ _ e =>
      WeakEquivalence (ComposableArrows.hom (C := CofibrantObject C) (n := 1) e.edge)) Q) :
    IsLocalizationAt (fun _ _ e =>
      WeakEquivalence (ComposableArrows.hom (C := BifibrantObject C) (n := 1) e.edge))
      (nerveMap BifibrantObject.ιCofibrantObject ≫ Q) := by
  obtain ⟨Z, p, hp, i, hi⟩ := exists_markedAnodyne_to_natural
    (overPointFunctor.obj (cofibrantMarkedNerve C))
  have hi' := isCartesianEquivalence_of_markedAnodyne i hi
  obtain ⟨hZ, h₁⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp) i hi'
  have hAbsolute := (equivalentReplacementNerves_of_combinatorial C hC).2.2.2.1
  obtain ⟨-, h₂⟩ := isLocalizationAt_of_relativeNerve (isCartesianFibrant_natural p hp)
    (overPointFunctor.map (bifibrantToCofibrantNerve C) ≫ i)
    ((cartesianEquivalences _).comp_mem _ _ hAbsolute hi')
  obtain ⟨f, hf⟩ := HigherAlgebra.Localization.exists_areHomotopic_comp_of_isLocalizationAt h₁ hQ.1
  have hEq := HigherAlgebra.Localization.categoricalEquivalences_of_isLocalizationAt h₁ hQ hf
  apply HigherAlgebra.Localization.isLocalizationAt_of_areHomotopic
    (HigherAlgebra.Localization.isLocalizationAt_comp_of_categoricalEquivalences h₂ hEq)
  let inc : nerve (BifibrantObject C) ⟶ nerve (CofibrantObject C) :=
    nerveMap BifibrantObject.ιCofibrantObject
  let j : nerve (CofibrantObject C) ⟶ Z := i.left.hom
  let k : Z ⟶ E := f
  change AreHomotopic ((inc ≫ j) ≫ k) (inc ≫ Q)
  have h : AreHomotopic (inc ≫ j ≫ k) (inc ≫ Q) := hf.comp_left inc
  exact (Category.assoc inc j k).symm ▸ h


variable {A : Type u} [Category.{v} A] [ModelCategory A]
  {I : Type w} [SmallCategory I] [ModelCategory (I ⥤ A)]

private abbrev strictEvaluation :
    I × CofibrantObject (I ⥤ A) ⥤ A :=
  Functor.uncurry.obj (CofibrantObject.ι (C := I ⥤ A)).flip

private def raisedEvaluation
    (h : ∀ x, IsCofibrant ((strictEvaluation (A := A) (I := I)).obj x)) :
    nerve (AsSmall.{max u v} I) ⊗ nerve (CofibrantObject (I ⥤ A)) ⟶
      (SSet.uliftFunctor.{w, max u v}).obj (nerve A) :=
  let B := CofibrantObject (I ⥤ A)
  let up : nerve B ⟶ SSet.uliftFunctor.{0, max w u v}.obj (nerve B) :=
    { app := fun _ => ↾ULift.up
      naturality := fun _ _ _ => rfl }
  let raised : AsSmall.{max u v} I × AsSmall.{0} B ⥤ AsSmall.{w} (CofibrantObject A) :=
    AsSmall.down.prod AsSmall.down ⋙ (cofibrantObjects A).lift strictEvaluation h ⋙ AsSmall.up
  (nerve (AsSmall.{max u v} I) ◁ (up ≫ (nerveAsSmallIso.{_, _, 0} B).hom)) ≫
    nerveProdComparison (AsSmall.{max u v} I) (AsSmall.{0} B) ≫ nerveMap raised ≫
    (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
    (SSet.uliftFunctor.{w, max u v}).map (nerveMap CofibrantObject.ι)

private theorem raisedEvaluation_inverts
    (h : ∀ x, IsCofibrant ((strictEvaluation (A := A) (I := I)).obj x))
    {D : SSet.{max u v}} [D.Quasicategory] {L : nerve A ⟶ D}
    (hL : IsLocalizationAt (fun _ _ e =>
      WeakEquivalence (ComposableArrows.hom (C := A) (n := 1) e.edge)) L) :
    InvertsMorphisms (fun _ _ e => diagramWeakEquivalences I A
      (ComposableArrows.hom (C := CofibrantObject (I ⥤ A)) (n := 1) e.edge).hom)
      (curry (raisedEvaluation h ≫ (SSet.uliftFunctor.{w, max u v}).map L)) := by
  let U := SSet.uliftFunctor.{w, max u v}
  have : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have : ((ihom (nerve (AsSmall.{max u v} I))).obj (U.obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  intro _ _ e he
  apply (HigherAlgebra.Localization.isEquivalenceEdge_yonedaEquiv_symm_comp_iff e _).1
  apply (isEquivalenceEdge_iff_pointwise _).2
  intro j
  rw [← curry_natural_left, uncurry_curry, ← Category.assoc,
    lift_whiskerLeft, Category.id_comp, ← Category.assoc]
  let a := lift (SSet.const j) (SSet.yonedaEquiv.symm e.edge) ≫ raisedEvaluation h
  change IsEquivalenceEdge (a ≫ U.map L)
  have ha := (HigherAlgebra.Localization.isLocalizationAt_uliftFunctor_map.{w, max u v} hL).1
  let ea := Edge.mk' (SSet.yonedaEquiv a)
  have hEq : a = SSet.yonedaEquiv.symm ea.edge := by simp [ea, Edge.mk'_edge]
  rw [hEq]
  apply (HigherAlgebra.Localization.isEquivalenceEdge_yonedaEquiv_symm_comp_iff ea _).2
  apply ha ea
  change WeakEquivalence (ComposableArrows.hom (C := A) (n := 1) (SSet.yonedaEquiv a).down)
  dsimp only [a]
  rw [SSet.yonedaEquiv_comp]
  have hPair : SSet.yonedaEquiv (lift (SSet.const j) (SSet.yonedaEquiv.symm e.edge)) =
      (SSet.yonedaEquiv (SSet.const j : Δ[1] ⟶ nerve (AsSmall.{max u v} I)), e.edge) := by
    let idSimplex := SSet.yonedaEquiv (𝟙 (Δ[1] : SSet.{max w u v}))
    change ((SSet.const j).app (op ⦋1⦌) idSimplex,
      (SSet.yonedaEquiv.symm e.edge).app (op ⦋1⦌) idSimplex) = _
    exact congrArg (fun s => ((SSet.const j).app (op ⦋1⦌) idSimplex, s))
      (SSet.yonedaEquiv_symm_app_id e.edge)
  rw [hPair]
  let x := SSet.yonedaEquiv (SSet.const j : Δ[1] ⟶ nerve (AsSmall.{max u v} I))
  let y := e.edge
  let i : I := AsSmall.down.obj (j.obj 0)
  change WeakEquivalence (ComposableArrows.hom (C := A) (n := 1)
    ((raisedEvaluation h).app (op ⦋1⦌) (x, y)).down)
  have hChain : ((raisedEvaluation h).app (op ⦋1⦌) (x, y)).down =
      (strictEvaluation.mapComposableArrows 1).obj
        (((AsSmall.down.mapComposableArrows 1).obj x).prod' y) := by
    rfl
  rw [hChain]
  change WeakEquivalence ((y.obj 0).obj.map (AsSmall.down.map x.hom) ≫ y.hom.hom.app i)
  have hId : AsSmall.down.map (ComposableArrows.hom (C := AsSmall.{max u v} I) (n := 1)
      (SSet.yonedaEquiv (SSet.const j : Δ[1] ⟶ nerve (AsSmall.{max u v} I)))) = 𝟙 i := by
    let j' : ComposableArrows (AsSmall.{max u v} I) 0 := j
    change AsSmall.down.map (j'.map (homOfLE (by decide : (0 : Fin 1) ≤ 0))) = _
    have hj : homOfLE (by decide : (0 : Fin 1) ≤ 0) = 𝟙 (0 : Fin 1) :=
      Subsingleton.elim _ _
    exact congrArg (fun f => AsSmall.down.map (j'.map f)) hj |>.trans
      ((congrArg (fun f => AsSmall.down.map f) (CategoryTheory.Functor.map_id j' _)).trans
        (CategoryTheory.Functor.map_id AsSmall.down _))
  have hMap : (y.obj 0).obj.map (AsSmall.down.map x.hom) = 𝟙 ((y.obj 0).obj.obj i) :=
    congrArg ((y.obj 0).obj.map) hId |>.trans (CategoryTheory.Functor.map_id _ _)
  rw [hMap]
  let f : (y.obj 0).obj.obj i ⟶ (y.obj 1).obj.obj i := y.hom.hom.app i
  exact (Category.id_comp f).symm ▸ (diagramWeakEquivalences_iff _).1 he i


open HigherAlgebra.Localization in
/-- HA 1.3.4.25, conditional on the comparison on the ordinary nerve of the bifibrant diagrams
exhibiting its target as the localization at their weak equivalences. The hypothesis uses the
restriction of the stated evaluation map, followed by the given coefficient localization. -/
public theorem strictModelDiagramLocalization_of_bifibrantEvaluation
    (hComparison : ∀ (A : Type u) [Category.{v} A] [ModelCategory A]
      (_ : IsCombinatorialModelCategory.{w} A) (I : Type w) [SmallCategory I]
      [ModelCategory (I ⥤ A)]
      (_hW : weakEquivalences (I ⥤ A) = diagramWeakEquivalences I A)
      (_hModel : fibrations (I ⥤ A) = projectiveFibrations I A ∨
        cofibrations (I ⥤ A) = injectiveCofibrations I A)
      (D : SSet.{max u v}) [D.Quasicategory] (L : nerve A ⟶ D),
      IsLocalizationAt (fun _ _ e =>
        WeakEquivalence (ComposableArrows.hom (C := A) (n := 1) e.edge)) L →
      let B := CofibrantObject (I ⥤ A)
      let ev : I × B ⥤ A := Functor.uncurry.obj (CofibrantObject.ι (C := I ⥤ A)).flip
      ∀ h : ∀ x, IsCofibrant (ev.obj x),
        let J := AsSmall.{max u v} I
        let K := AsSmall.{0} B
        let raised : J × K ⥤ AsSmall.{w} (CofibrantObject A) :=
          AsSmall.down.prod AsSmall.down ⋙ (cofibrantObjects A).lift ev h ⋙ AsSmall.up
        let U := SSet.uliftFunctor.{w, max u v}
        let comparison := curry (nerveProdComparison J K ≫ nerveMap raised ≫
          (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫
          U.map (nerveMap CofibrantObject.ι ≫ L))
        let up : nerve B ⟶ SSet.uliftFunctor.{0, max w u v}.obj (nerve B) :=
          { app := fun _ => ↾ULift.up
            naturality := fun _ _ _ => rfl }
        IsLocalizationAt (fun _ _ e =>
          WeakEquivalence (ComposableArrows.hom (C := BifibrantObject (I ⥤ A)) (n := 1) e.edge))
          (nerveMap BifibrantObject.ιCofibrantObject ≫ up ≫ (nerveAsSmallIso.{_, _, 0} B).hom ≫
            comparison)) :
    HASpec.strictModelDiagramLocalization.{w, v, u} := by
  intro A _ _ hA I _ _ hW hModel
  let h := strictEvaluation_isCofibrant hA hW hModel
  refine ⟨h, ?_⟩
  intro D _ L hL E _ Q hQ
  let U := SSet.uliftFunctor.{w, max u v}
  let J := AsSmall.{max u v} I
  let B := CofibrantObject (I ⥤ A)
  let cmp : nerve B ⟶ (ihom (nerve J)).obj (U.obj D) :=
    curry (raisedEvaluation h ≫ U.map L)
  let K := AsSmall.{0} B
  let raised : J × K ⥤ AsSmall.{w} (CofibrantObject A) :=
    AsSmall.down.prod AsSmall.down ⋙ (cofibrantObjects A).lift strictEvaluation h ⋙ AsSmall.up
  let baseEval : nerve J ⊗ nerve K ⟶ U.obj D :=
    nerveProdComparison J K ≫ nerveMap raised ≫
      (nerveAsSmallIso.{u, v, w} (CofibrantObject A)).inv ≫ U.map (nerveMap CofibrantObject.ι ≫ L)
  let up : nerve B ⟶ SSet.uliftFunctor.{0, max w u v}.obj (nerve B) :=
    { app := fun _ => ↾ULift.up
      naturality := fun _ _ _ => rfl }
  let i := up ≫ (nerveAsSmallIso.{_, _, 0} B).hom
  have hCmp : i ≫ curry baseEval = cmp := by
    rw [← curry_natural_left]
    simp only [cmp, baseEval, i, raised, raisedEvaluation, Functor.map_comp, Category.assoc]
    rfl
  have : (U.obj D).Quasicategory := (quasicategory_ulift_iff D).2 inferInstance
  have : ((ihom (nerve J)).obj (U.obj D)).Quasicategory :=
    functorSimplicialSet_quasicategory _ _
  have hEdge : (fun x y (e : (nerve B).Edge x y) =>
        WeakEquivalence (ComposableArrows.hom (C := B) (n := 1) e.edge)) =
      (fun x y (e : (nerve B).Edge x y) =>
        diagramWeakEquivalences I A (ComposableArrows.hom (C := B) (n := 1) e.edge).hom) := by
    funext x y e
    apply propext
    rw [weakEquivalence_iff_of_objectProperty (I ⥤ A), weakEquivalence_iff, hW]
  obtain ⟨F, hF⟩ := exists_areHomotopic_comp_of_isLocalizationAt hQ
    (raisedEvaluation_inverts h hL)
  have hQbf := isLocalizationAt_bifibrantRestriction (diagramModel_isCombinatorial hA hW hModel)
    (hEdge.symm ▸ hQ)
  have hbf := hComparison A hA I hW hModel D L hL h
  let inc : nerve (BifibrantObject (I ⥤ A)) ⟶ nerve B :=
    nerveMap BifibrantObject.ιCofibrantObject
  change IsLocalizationAt _ (inc ≫ (up ≫ (nerveAsSmallIso B).hom ≫ curry baseEval)) at hbf
  have hCmp' : up ≫ (nerveAsSmallIso B).hom ≫ curry baseEval = cmp :=
    (Category.assoc _ _ _).symm.trans hCmp
  rw [hCmp'] at hbf
  have hComp : AreHomotopic ((nerveMap BifibrantObject.ιCofibrantObject ≫ Q) ≫ F)
      (nerveMap BifibrantObject.ιCofibrantObject ≫ cmp) := by
    rw [Category.assoc]
    exact hF.comp_left (nerveMap BifibrantObject.ιCofibrantObject)
  have he := categoricalEquivalences_of_isLocalizationAt hQbf hbf hComp
  refine ⟨F, he, ?_⟩
  change AreHomotopic (Q ≫ F) (up ≫ (nerveAsSmallIso B).hom ≫ curry baseEval)
  exact hCmp'.symm ▸ hF

end HABook
