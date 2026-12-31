module

public import HASpec.Ch04.S08.S01.I017
import HABook.Ch04.S08.S01.I016
import HigherAlgebra.Presentable.RightAdjointsFromOpposite
import HigherToposTheory.Chapter2.CartesianFiberSequences
import HigherToposTheory.Chapter5.AdjointFunctorCategories
import HigherToposTheory.Chapter5.PresentableAdjointFunctor
import HigherToposTheory.Chapter5.PresentableRightLimitSections
import HigherToposTheory.Chapter5.PresentableSmallLimits
import HigherToposTheory.Chapter5.QuasicategoryAdjunctionTransport
import HigherToposTheory.Chapter5.RightAdjointEssentiallyLocallySmall
import HigherToposTheory.Chapter6.UniversalToposSheafMorphisms

open CategoryTheory MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (lift fst snd comp_lift)
open HigherToposTheory HigherToposTheory.AdjointFunctorCategories
open HigherToposTheory.ColimitPreservingBifunctors (sliceLeft sliceLeft_curry sliceRight)
open HigherToposTheory.PointwiseKanExtension (quasicategory_fullSubcategory)
open HigherToposTheory.UniversalToposSheafMorphisms
  (limitPreservingFunctors isLimitDiagram_limitPreservingFunctors_iff)
open LeanFormalizations.Quasicategories (opFunctor_map_const_vertex)
open scoped Simplicial

universe u

namespace HABook

private theorem isPresentable_tensorRightAdjoints
    (C D : SmallQuasicategory.{u + 1})
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1) :
    letI : C.1.Quasicategory := C.2
    letI : D.1.Quasicategory := D.2
    letI : ((ihom C.1.op).obj D.1).Quasicategory := quasicategory_ihom _ _
    let RFun (X Y : SSet.{u + 1}) : ((ihom X.op).obj Y).Subcomplex :=
      fullSubcategory ((ihom X.op).obj Y) fun x ↦
        ∃ L : Y ⟶ X.op, IsQuasicategoryLeftAdjoint L
          ((functionSpaceVertexEquiv X.op Y).symm (HomotopyCategory.objEquiv x))
    let R : SSet.{u + 1} := RFun C.1 D.1
    let Rsq : SmallQuasicategory.{u + 1} := ⟨R, quasicategory_fullSubcategory _⟩
    IsPresentableQuasicategory.{u, u + 1} Rsq.1 := by
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  exact presentableRightAdjointsFromOpposite.{u} C.1 D.1 hC hD

set_option backward.isDefEq.respectTransparency false in
/-- Apply the right adjoint criterion to the opposite functor out of `C`. -/
private theorem funRight_eq_limitPreservingFunctors (C D : SSet.{u + 1})
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D) :
    (FunRight C.op D : ((ihom C.op).obj D).Subcomplex) =
      limitPreservingFunctors.{u} C D := by
  have : C.op.Quasicategory := quasicategory_op
  have : D.op.Quasicategory := quasicategory_op
  have : ((opFunctor ⋙ opFunctor).obj C).Quasicategory := quasicategory_op (X := C.op)
  apply congrArg (fullSubcategory ((ihom C.op).obj D))
  funext x
  let F := (functionSpaceVertexEquiv C.op D).symm (HomotopyCategory.objEquiv x)
  have hF : functorSimplicialSetVertexEquiv C.op D (HomotopyCategory.objEquiv x) = F := by
    apply (functionSpaceVertexEquiv C.op D).injective
    rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      Equiv.symm_apply_apply]
    exact (Equiv.apply_symm_apply _ _).symm
  change (∃ L : D ⟶ C.op, IsQuasicategoryLeftAdjoint L
    (functorSimplicialSetVertexEquiv C.op D (HomotopyCategory.objEquiv x))) =
    PreservesSmallLimits.{u} F
  rw [hF]
  apply propext
  refine ⟨fun ⟨_, h⟩ ↦ PreservesSmallLimits.of_isQuasicategoryLeftAdjoint h, ?_⟩
  intro h
  let εC := opFunctorCompOpFunctorIso.app C
  let εD := opFunctorCompOpFunctorIso.app D
  let : ((𝟭 SSet).obj C).Quasicategory := ‹C.Quasicategory›
  let : ((opFunctor ⋙ opFunctor).obj D).Quasicategory := quasicategory_op (X := D.op)
  let f : C ⟶ D.op := εC.inv ≫ opFunctor.map F
  have hf : PresheafAmbient.PreservesSmallColimits.{u, u + 1} f :=
    preservesSmallColimits_comp
      (preservesSmallColimits_of_categoricalEquivalences (categoricalEquivalences.of_isIso εC.inv))
      ((preservesSmallLimits_iff_preservesSmallColimits_op F).1 h)
  obtain ⟨G, hG⟩ :=
    (exists_rightAdjoint_iff_preservesSmallColimits_of_isLocallySmall.{u, u + 1}
      hC (HigherAlgebra.Presentable.isLocallySmallQuasicategory_op hD.1.1) f).2 hf
  refine ⟨εD.inv ≫ opFunctor.map G, hG.op.of_endpointIso εD.symm (Iso.refl C.op) ?_ ?_⟩
  · simp
  · change opFunctor.map f = F ≫ εD.inv
    dsimp only [f]
    rw [Functor.map_comp]
    change
      opFunctorCompOpFunctorIso.inv.app C.op ≫ (opFunctor ⋙ opFunctor).map F =
        (𝟭 SSet).map F ≫ opFunctorCompOpFunctorIso.inv.app D
    exact (opFunctorCompOpFunctorIso.inv.naturality F).symm

set_option backward.isDefEq.respectTransparency false in
private theorem preservesSmallLimits_tensorEvaluation (C D : SSet.{u + 1})
    [C.Quasicategory] [D.Quasicategory]
    (hC : IsPresentableQuasicategory.{u, u + 1} C)
    (hD : IsPresentableQuasicategory.{u, u + 1} D)
    (c : C.op _⦋0⦌) :
    PreservesSmallLimits.{u} ((FunRight C.op D).ι ≫ evalAtVertex c D) := by
  rw [show ((FunRight C.op D).ι ≫ evalAtVertex c D) =
      (fun S : ((ihom C.op).obj D).Subcomplex ↦ S.ι ≫ evalAtVertex c D) (FunRight C.op D) from rfl]
  rw [funRight_eq_limitPreservingFunctors C D hC hD]
  intro K _ q hq
  rw [← Category.assoc]
  apply (isLimitDiagram_limitPreservingFunctors_iff.{u} q ?_).1 hq c
  intro a
  exact hD.exists_limitDiagram.{u, 0} _

set_option backward.isDefEq.respectTransparency false in
/-- Lift the curried evaluation through the right endpoint of the paired adjunctions. -/
private theorem exists_pairedTensorEvaluation (C D : SSet.{u + 1}) [D.Quasicategory] :
    let R := (FunRight C.op D : SSet.{u + 1})
    let eval : R ⊗ C.op ⟶ D := lift (snd R C.op) (fst R C.op) ≫ uncurry (FunRight C.op D).ι
    (∀ c : C.op _⦋0⦌, ∃ L : D ⟶ R,
      IsQuasicategoryLeftAdjoint L ((FunRight C.op D).ι ≫ evalAtVertex c D)) →
    ∃ (g : C ⊗ D ⟶ R) (s : C ⟶ Paired D R),
      (∀ c : C _⦋0⦌, IsQuasicategoryLeftAdjoint (sliceRight g c)
        ((FunRight C.op D).ι ≫ evalAtVertex (opObjEquiv.symm c) D)) ∧
      leftFamily (s ≫ leftEndpoint D R) = lift (snd D C) (fst D C) ≫ g ∧
      rightFamily (s ≫ rightEndpoint D R) = eval := by
  intro R eval hEval
  let : (functorSimplicialSet C.op D).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : R.Quasicategory := quasicategory_fullSubcategory _
  let q := curry eval
  have hq : Subcomplex.range q ≤ FunRight R D := by
    apply range_le_fullSubcategory_of_vertices
    intro c
    change ∃ L : D ⟶ R, IsQuasicategoryLeftAdjoint L
      (functorSimplicialSetVertexEquiv R D (q.app (op ⦋0⦌) c))
    have hv : functorSimplicialSetVertexEquiv R D (q.app (op ⦋0⦌) c) =
        (functionSpaceVertexEquiv R D).symm (q.app (op ⦋0⦌) c) := by
      apply (functionSpaceVertexEquiv R D).injective
      rw [← functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
        Equiv.symm_apply_apply]
      exact (Equiv.apply_symm_apply _ _).symm
    rw [hv, sliceLeft_curry, sliceLeft, ← Category.assoc,
      show lift (𝟙 R) (SSet.const c) ≫ lift (snd R C.op) (fst R C.op) =
        lift (SSet.const c) (𝟙 R) by simp [comp_lift],
      ← comp_evalAtVertex]
    exact hEval c
  let q' : C.op ⟶ (FunRight R D : SSet.{u + 1}) := Subcomplex.lift q hq
  let r : C ⟶ (FunRight R D : SSet.{u + 1}).op :=
    opFunctorCompOpFunctorIso.inv.app C ≫ opFunctor.map q'
  have hr : rightFamily r = eval := by
    have hr' : opFunctor.map r ≫ opFunctorCompOpFunctorIso.hom.app _ = q' := by
      dsimp only [r]
      rw [Functor.map_comp, Category.assoc]
      change _ ≫ (opFunctor ⋙ opFunctor).map q' ≫ opFunctorCompOpFunctorIso.hom.app _ = q'
      rw [opFunctorCompOpFunctorIso.hom.naturality, Functor.id_map]
      change opFunctorCompOpFunctorIso.inv.app C.op ≫ opFunctorCompOpFunctorIso.hom.app C.op ≫ q' = q'
      exact (opFunctorCompOpFunctorIso.app C.op).inv_hom_id_assoc q'
    unfold rightFamily
    calc
      _ = uncurry (q' ≫ (FunRight R D).ι) := by
        apply congrArg uncurry
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (FunRight R D).ι) hr')
      _ = eval := by
        change uncurry (Subcomplex.lift q hq ≫ (FunRight R D).ι) = eval
        rw [Subcomplex.lift_ι, uncurry_curry]
  have hp : trivialKanFibrations (rightEndpoint D R) := by
    rw [trivialKanFibrations_eq_rlp_monomorphisms]
    exact TwistedAttachment.endpointFibrations.2
  obtain ⟨t, ht⟩ := exists_section_of_trivialKanFibrations hp
  let s := r ≫ t
  have hs : s ≫ rightEndpoint D R = r := by
    dsimp only [s]
    rw [Category.assoc, ht, Category.comp_id]
  let l := leftFamily (s ≫ leftEndpoint D R)
  let g := lift (snd C D) (fst C D) ≫ l
  refine ⟨g, s, ?_, ?_, (congrArg rightFamily hs).trans hr⟩
  · intro c
    let a : (Δ[0] : SSet.{u + 1}) ⟶ C := SSet.const c
    have h := Families.adjoint_at (familyOfPairedMap_isPointwiseUnit s) a
    have hl : leftAt (s ≫ leftEndpoint D R) a = sliceRight g c := by
      change atPoint D a ≫ l = lift (SSet.const c) (𝟙 D) ≫
        (lift (snd C D) (fst C D) ≫ l)
      rw [← Category.assoc, comp_lift]
      simp [atPoint, a, SSet.comp_const]
    have he : rightAt (s ≫ rightEndpoint D R) a =
        (FunRight C.op D).ι ≫ evalAtVertex (opObjEquiv.symm c) D := by
      let c' : C.op _⦋0⦌ := opObjEquiv.symm c
      have ha : opPoint ≫ opFunctor.map a = SSet.const c' := by
        change (stdSimplex.opIso ⦋0⦌).inv ≫ opFunctor.map (SSet.const c) = _
        rw [opFunctor_map_const_vertex, Iso.inv_hom_id_assoc]
      rw [rightAt, ha, hs, hr]
      change atPoint R (SSet.const c') ≫
        (lift (snd R C.op) (fst R C.op) ≫ uncurry (FunRight C.op D).ι) = _
      rw [← Category.assoc, comp_lift, comp_evalAtVertex]
      simp [atPoint, SSet.comp_const, c']
      rfl
    change IsQuasicategoryLeftAdjoint (leftAt (s ≫ leftEndpoint D R) a)
      (rightAt (s ≫ rightEndpoint D R) a) at h
    rwa [hl, he] at h
  · change l = lift (snd D C) (fst D C) ≫ (lift (snd C D) (fst C D) ≫ l)
    rw [← Category.assoc, comp_lift]
    simp

/-- Once the restricted evaluations are accessible, the adjoint functor theorem gives the
pointwise left adjoints, and the paired endpoint lift supplies both strict families. -/
private theorem exists_tensorRightAdjoints_paired_of_accessibility
    (C D : SmallQuasicategory.{u + 1})
    (hC : IsPresentableQuasicategory.{u, u + 1} C.1)
    (hD : IsPresentableQuasicategory.{u, u + 1} D.1) :
    let R := (FunRight C.1.op D.1 : SSet.{u + 1})
    (∀ c : C.1.op _⦋0⦌, ∃ κ : Cardinal.{u}, IsSmallKappaContinuous.{u + 1, u, u}
      ((FunRight C.1.op D.1).ι ≫ evalAtVertex c D.1) κ) →
    letI : D.1.Quasicategory := D.2
    ∃ (g : C.1 ⊗ D.1 ⟶ R) (s : C.1 ⟶ Paired D.1 R),
      (∀ c : C.1 _⦋0⦌, IsQuasicategoryLeftAdjoint (sliceRight g c)
        ((FunRight C.1.op D.1).ι ≫ evalAtVertex (opObjEquiv.symm c) D.1)) ∧
      leftFamily (s ≫ leftEndpoint D.1 R) = lift (snd D.1 C.1) (fst D.1 C.1) ≫ g ∧
      rightFamily (s ≫ rightEndpoint D.1 R) =
        lift (snd R C.1.op) (fst R C.1.op) ≫ uncurry (FunRight C.1.op D.1).ι := by
  intro R hAccessible
  let : C.1.Quasicategory := C.2
  let : D.1.Quasicategory := D.2
  let : (functorSimplicialSet C.1.op D.1).Quasicategory := functorSimplicialSet_quasicategory _ _
  let : R.Quasicategory := quasicategory_fullSubcategory _
  have hR : IsPresentableQuasicategory.{u, u + 1} R :=
    isPresentable_tensorRightAdjoints C D hC hD
  apply exists_pairedTensorEvaluation C.1 D.1
  intro c
  exact (PresentableAdjointFunctor.exists_leftAdjoint_iff_accessible_and_preservesSmallLimits_inAmbient.{u, 0}
    ((FunRight C.1.op D.1).ι ≫ evalAtVertex c D.1) hR hD).2
    ⟨hAccessible c, preservesSmallLimits_tensorEvaluation C.1 D.1 hC hD c⟩

end HABook
