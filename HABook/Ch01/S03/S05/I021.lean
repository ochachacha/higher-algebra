module

public import HASpec.Ch01.S03.S05.I021
import HigherToposTheory.Chapter6.CoproductDiagramLegs
import HigherToposTheory.Chapter6.SiteSheafUniversalProperty
import HABook.Ch01.S03.S04.I022
public import HigherAlgebra.GrothendieckAbelian.ChainComplexTStructure
import HigherAlgebra.GrothendieckAbelian.InjectiveModelStructure
import HigherAlgebra.GrothendieckAbelian.FilteredColimitQuasiIso
import HigherAlgebra.Localization.Composition
import HigherAlgebra.ModelCategory.HomotopyColimitRecognition
import HigherAlgebra.DGCategory.Nerve.ChainComplexesUnderlying
import HigherAlgebra.GrothendieckAbelian.OrdinaryNerveLocalization
public import HigherAlgebra.Stable.RightCompleteTStructure
import HigherAlgebra.DGCategory.Nerve.FullSubcategoryCofibers
import HigherAlgebra.Homology.KInjectiveLifting
import HigherAlgebra.Stable.Evaluation
import HigherToposTheory.Chapter5.AdjointColimitPreservation
-- Reuse the homology comparison for suspension in the nerve of all complexes.
import all HigherAlgebra.GrothendieckAbelian.ChainComplexTStructure
import HigherAlgebra.GrothendieckAbelian.DerivedCategoryStable
import HigherAlgebra.GrothendieckAbelian.DerivedLocalization
import HigherAlgebra.DGCategory.Nerve.ComplexHomotopyCategory
import HigherAlgebra.Stable.ClosedUnderFiberSequences
import HigherAlgebra.Stable.TStructureInvariance
import HigherToposTheory.Chapter5.CombinatorialModelPresentability
import HigherToposTheory.Chapter5.PresheafRecognition
import Mathlib.Basic.Countable.Small
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives

/-! # The homological t-structure and its right completeness criterion -/

public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite HigherToposTheory
open HigherAlgebra HigherAlgebra.DGCategory HigherAlgebra.GrothendieckAbelian HigherAlgebra.Stable
open HigherToposTheory.StronglySaturatedClasses (squareRightEdge squareTopEdge)
open HigherToposTheory.CombinatorialModelPresentability (isReflectiveSubcategory_essentialImage)
open LeanFormalizations.Quasicategories (IsZero)
open scoped Simplicial ZeroObject

universe w v u

namespace HABook
variable {A : Type u} [Category.{v} A] [Abelian A]

private abbrev allComplexesModel (D : (chainComplexDGCategory A).NerveModel) :
    (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ => True)).NerveModel :=
  let bare (n : ℕ) : (fullChainComplexDGCategory
      (fun _ : ChainComplex A ℤ => True)).Family n ≃ (chainComplexDGCategory A).Family n :=
    { toFun := ofInduced
      invFun := fun y => ⟨fun i => ⟨y.1 i, trivial⟩, fun I {_ _ _} h => y.2 I h⟩
      left_inv := fun ⟨X, f⟩ => Sigma.ext (funext fun _ => rfl) (heq_of_eq rfl)
      right_inv := fun ⟨X, f⟩ => rfl }
  let pack (n : ℕ) :
      (fullChainComplexDGCategory (fun _ : ChainComplex A ℤ => True)).CoherentFamily n ≃
        (chainComplexDGCategory A).CoherentFamily n :=
    Equiv.subtypeEquiv (bare n) fun _ => Iff.rfl
  ⟨D.toSSet, fun n => (D.equiv n).trans (pack n).symm, fun m n α s =>
    (bare m).injective (by
      let t := (pack n).symm (D.equiv n s)
      have ht : ofInduced t.1 = (D.equiv n s).1 :=
        congrArg Subtype.val ((pack n).apply_symm_apply _)
      change (D.equiv m (D.toSSet.map α.op s)).1 =
        ofInduced ((fullChainComplexDGCategory _).pullback α.toOrderHom t.1)
      exact (D.equiv_map m n α s).trans
        ((congrArg ((chainComplexDGCategory A).pullback α.toOrderHom) ht.symm).trans
          (ofInduced_pullback α.toOrderHom t.1).symm))⟩

private theorem nonempty_homology_iso (D : (chainComplexDGCategory A).NerveModel)
    {x y : D.toSSet _⦋0⦌} (e : SSet.HomotopyCategory.mk x ≅ SSet.HomotopyCategory.mk y) (n : ℤ) :
    Nonempty ((D.vertex x).homology n ≅ (D.vertex y).homology n) := by
  obtain ⟨F, -, -, -, hobj, -, -⟩ := (allComplexesModel D).exists_functor_homotopyCategory_of_chainComplexes
  let H : HomotopyCategory A (.down ℤ) ⥤ A :=
    CategoryTheory.Quotient.lift _ (HomologicalComplex.homologyFunctor A (.down ℤ) n)
      fun _ _ _ _ ⟨ht⟩ => ht.homologyMap_eq n
  exact ⟨eqToIso (congrArg H.obj (hobj x)).symm ≪≫ (F ⋙ H).mapIso e ≪≫
    eqToIso (congrArg H.obj (hobj y))⟩

private theorem isClosedUnderFiberSequences_essentialImage {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory]
    {j : D ⟶ C} {L : C ⟶ D} (hC : IsStable C) (hD : IsStable D)
    (hj : SimplicialMap.IsFullyFaithful j) (hAdj : IsQuasicategoryLeftAdjoint L j) :
    IsClosedUnderFiberSequences (essentialImageProperty j) := by
  let R := essentialImageProperty j
  let E : SSet.{u} := fullSubcategory C R
  let ι : E ⟶ C := (fullSubcategory C R).ι
  have : E.Quasicategory := fullSubcategory_quasicategory R
  have hE := (isStable_iff_of_categoricalEquivalences (categoricalEquivalences_toEssentialImage hj)).1 hD
  obtain ⟨L', hAdj'⟩ := isReflectiveSubcategory_essentialImage hAdj hj
  have hExact : IsExact ι :=
    (preservesFiniteLimits_iff_isExact hE hC).1 (fun _ _ q hq => hAdj'.isLimitDiagram_comp q hq)
  obtain ⟨z, hz⟩ := hE.1
  have hZero : ∃ z, IsZero C z ∧ R (SSet.HomotopyCategory.mk z) :=
    ⟨ι.app (op ⦋0⦌) z, hExact.isZero_app hz, (mem_fullSubcategory_obj_zero R z.1).1 z.2⟩
  have hFib : IsClosedUnderFibers R :=
    (isClosedUnderFibers_iff hC.hasFiber hZero).2 ⟨inferInstance, fun f hf => by
      let f' : (Δ[1] : SSet.{u}) ⟶ E := SSet.Subcomplex.lift f hf
      obtain ⟨τ, hτ, hEq⟩ := hE.hasFiber f'
      refine ⟨τ ≫ ι, hExact.isFiberSequence_comp hτ, ?_,
        (mem_fullSubcategory_obj_zero R _).1 ((τ.app (op ⦋0⦌) (squareShapeVertex 0 0)).2)⟩
      change _ ≫ τ ≫ ι = f
      rw [← Category.assoc, show _ ≫ τ = f' from hEq]
      exact SSet.Subcomplex.lift_ι f hf⟩
  have hCof : IsClosedUnderCofibers R :=
    (isClosedUnderCofibers_iff hC.hasCofiber hZero).2 ⟨inferInstance, fun f hf => by
      let f' : (Δ[1] : SSet.{u}) ⟶ E := SSet.Subcomplex.lift f hf
      obtain ⟨τ, hτ, hEq⟩ := hE.hasCofiber f'
      refine ⟨τ ≫ ι, hExact.isCofiberSequence_comp hE hC hτ, ?_,
        (mem_fullSubcategory_obj_zero R _).1 ((τ.app (op ⦋0⦌) (squareShapeVertex 1 1)).2)⟩
      change (SSet.ι₀ ≫ τ) ≫ ι = f
      rw [hEq]
      exact SSet.Subcomplex.lift_ι f hf⟩
  exact ⟨hZero, fun σ hσ hX => ⟨fun h₀ =>
    hCof σ ((hC.isFiberSequence_iff_isCofiberSequence σ).1 hσ) h₀ hX, hFib σ hσ hX⟩⟩

variable [IsGrothendieckAbelian.{w} A]

/-- The differential graded nerve of injectively fibrant complexes is stable, with the
t-structure given by vanishing homology in negative and positive degrees. This is the
t-structure clause of Higher Algebra, Proposition 1.3.5.21. -/
theorem grothendieckDerivedTStructure
    (M : (fullChainComplexDGCategory (isFibrant (A := A))).NerveModel) :
    M.toSSet.Quasicategory ∧ IsStable M.toSSet ∧ IsTStructure
      (fun X => ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
        ∀ k < 0, Limits.IsZero ((M.vertex x).obj.homology k))
      (fun X => ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
        ∀ k > 0, Limits.IsZero ((M.vertex x).obj.homology k)) := by
  have : EnoughInjectives A := IsGrothendieckAbelian.enoughInjectives.{w}
  let D := (chainComplexDGCategory A).nerveModel
  let U := allComplexesModel D
  obtain ⟨hCq, hC, hT⟩ := quasicategory_and_isStable_and_isTStructure_of_chainComplexes U
  obtain ⟨hDq, hD⟩ := quasicategory_and_isStable_of_fibrant M
  obtain ⟨j, L, hj, -, hff, hAdj⟩ := exists_derivedLocalization (fun _ => Iff.rfl) M D
  let R := essentialImageProperty j
  have hjObj (x : M.toSSet _⦋0⦌) : D.vertex (j.app (op ⦋0⦌) x) = (M.vertex x).obj :=
    congrArg (fun f : (chainComplexDGCategory A).Family 0 => f.1 0) (hj 0 x)
  have hR : IsClosedUnderFiberSequences R := isClosedUnderFiberSequences_essentialImage hC hD hff hAdj
  have hROfFibrant (x : D.toSSet _⦋0⦌) (hx : isFibrant (D.vertex x)) : R (SSet.HomotopyCategory.mk x) := by
    let y := M.ofObject ⟨D.vertex x, hx⟩
    have hv : D.vertex (j.app (op ⦋0⦌) y) = D.vertex x := by
      rw [hjObj, M.vertex_ofObject]
    have he := congrArg D.ofObject hv
    rw [D.ofObject_vertex, D.ofObject_vertex] at he
    exact ⟨SSet.HomotopyCategory.mk y, ⟨eqToIso (congrArg SSet.HomotopyCategory.mk he)⟩⟩
  have hRestr := hT.restrict hC hR (fun σ hσ hmid _ hright => by
    obtain ⟨q, ⟨i⟩, hf, _⟩ := (shift_coconnectiveFibrant_iff _).1 hright
    exact (hR.2 σ hσ hmid).2 (hR.isClosedUnderIsomorphisms.of_iso i (hROfFibrant q hf)))
  have : (essentialImageSubcategory j : SSet.{max u v}).Quasicategory :=
    fullSubcategory_quasicategory R
  have ht := hRestr.inverseImage (hR.isStable_fullSubcategory hC)
    (categoricalEquivalences_toEssentialImage hff)
  change IsTStructure
    ((connectiveChain U).inverseImage (SSet.mapHomotopyCategory ((toEssentialImage j) ≫
      (essentialImageSubcategory j).ι)))
    ((coconnectiveFibrant U).inverseImage (SSet.mapHomotopyCategory ((toEssentialImage j) ≫
      (essentialImageSubcategory j).ι))) at ht
  rw [toEssentialImage_ι] at ht
  refine ⟨hDq, hD, ?_⟩
  convert ht using 1
  · ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    change (∃ y, SSet.HomotopyCategory.mk y = SSet.HomotopyCategory.mk x ∧ _) ↔ (∃ y, SSet.HomotopyCategory.mk y = SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) x) ∧ _)
    constructor
    · rintro ⟨y, h, hy⟩
      have he := SSet.HomotopyCategory.objEquiv.symm.injective h
      subst y
      refine ⟨j.app (op ⦋0⦌) x, rfl, fun k hk => ?_⟩
      change Limits.IsZero ((D.vertex (j.app (op ⦋0⦌) x)).homology k)
      rw [hjObj]
      exact hy k hk
    · rintro ⟨y, h, hy⟩
      have he := SSet.HomotopyCategory.objEquiv.symm.injective h
      subst y
      refine ⟨x, rfl, fun k hk => ?_⟩
      have hz : Limits.IsZero ((D.vertex (j.app (op ⦋0⦌) x)).homology k) := hy k hk
      rwa [hjObj] at hz
  · ext X
    induction X using SSet.HomotopyCategory.rec with | mk x => ?_
    change (∃ y, SSet.HomotopyCategory.mk y = SSet.HomotopyCategory.mk x ∧ _) ↔
      (∃ y, Nonempty (SSet.HomotopyCategory.mk y ≅ SSet.HomotopyCategory.mk (j.app (op ⦋0⦌) x)) ∧ isFibrant (D.vertex y) ∧ _)
    constructor
    · rintro ⟨y, h, hy⟩
      have he := SSet.HomotopyCategory.objEquiv.symm.injective h
      subst y
      refine ⟨j.app (op ⦋0⦌) x, ⟨Iso.refl _⟩, ?_, ?_⟩
      · rw [hjObj]
        exact (M.vertex x).property
      · intro k hk
        change Limits.IsZero ((D.vertex (j.app (op ⦋0⦌) x)).homology k)
        rw [hjObj]
        exact hy k hk
    · rintro ⟨y, ⟨i⟩, -, hy⟩
      refine ⟨x, rfl, fun k hk => ?_⟩
      have hz := (hy k hk).of_iso (nonempty_homology_iso D i k).some.symm
      exact (hjObj x) ▸ hz

variable (M : (fullChainComplexDGCategory (isFibrant (A := A))).NerveModel)

private abbrev leZero : ObjectProperty M.toSSet.HomotopyCategory :=
  fun X => ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
    ∀ k > 0, Limits.IsZero ((M.vertex x).obj.homology k)

/-- An injectively fibrant complex in every coconnective shift is contractible. -/
private theorem isZero_of_all_coconnective_shifts
    (x : M.toSSet _⦋0⦌) (hx : ∀ n, shift (leZero M) n (SSet.HomotopyCategory.mk x)) :
    LeanFormalizations.Quasicategories.IsZero M.toSSet x := by
  let D := (chainComplexDGCategory A).nerveModel
  let U := allComplexesModel D
  obtain ⟨hq, hD⟩ := quasicategory_and_isStable_of_allChainComplexes U
  obtain ⟨hq', hM⟩ := quasicategory_and_isStable_of_fibrant M
  obtain ⟨j, L, hj, -, -, hAdj⟩ := exists_derivedLocalization (fun _ => Iff.rfl) M D
  have hExact : IsExact j :=
    (preservesFiniteLimits_iff_isExact hM hD).1 (fun _ _ q hq => hAdj.isLimitDiagram_comp q hq)
  have hjObj (y : M.toSSet _⦋0⦌) : D.vertex (j.app (op ⦋0⦌) y) = (M.vertex y).obj :=
    congrArg (fun F : (chainComplexDGCategory A).Family 0 => F.1 0) (hj 0 y)
  have hShift {y z : M.toSSet _⦋0⦌} (h : IsSuspension y z) (k : ℤ) :
      Nonempty ((M.vertex z).obj.homology k ≅ (M.vertex y).obj.homology (k - 1)) := by
    have hp := nonempty_homology_iso_of_isSuspension_all (M := U) (h.map hM hD hExact) k
    change Nonempty ((D.vertex (j.app (op ⦋0⦌) z)).homology k ≅
      (D.vertex (j.app (op ⦋0⦌) y)).homology (k - 1)) at hp
    simpa only [hjObj] using hp
  have hv (n : ℤ) : Limits.IsZero ((M.vertex x).obj.homology n) := by
    let m : ℕ := (1 - n).toNat
    have hm : n + (m : ℤ) > 0 := by dsimp [m]; omega
    obtain ⟨s, hs, ⟨y, hy, hv⟩, hsx⟩ := hx (-(m : ℤ))
    have ey : y = s 0 := SSet.HomotopyCategory.objEquiv.symm.injective hy
    have ex : s (-(m : ℤ)) = x := SSet.HomotopyCategory.objEquiv.symm.injective hsx
    have hIso (t : ℕ) : Nonempty
        ((M.vertex (s (-(m : ℤ) + t))).obj.homology (n + t) ≅
          (M.vertex (s (-(m : ℤ)))).obj.homology n) := by
      induction t with
      | zero =>
        simp only [Nat.cast_zero, add_zero]
        exact ⟨Iso.refl _⟩
      | succ t ih =>
        have h := hShift (hs (-(m : ℤ) + t)) (n + (t : ℤ) + 1)
        rw [add_sub_cancel_right] at h
        simpa only [Nat.cast_succ, ← add_assoc] using h.map (fun e => e ≪≫ ih.some)
    have h := hIso m
    rw [neg_add_cancel, ex] at h
    exact ((ey ▸ hv) _ hm).of_iso h.some.symm
  let K := (M.vertex x).obj
  have hq0 : QuasiIso (0 : K ⟶ 0) := by
    rw [quasiIso_iff]
    intro n
    rw [quasiIsoAt_iff_isIso_homologyMap]
    have h0 : Limits.IsZero ((0 : ChainComplex A ℤ).homology n) :=
      (HomologicalComplex.homologyFunctor A (.down ℤ) n).map_isZero (isZero_zero _)
    exact (hv n).isIso h0 _
  obtain ⟨e, he⟩ := HigherAlgebra.Homology.exists_homotopyEquiv_of_rlp (0 : K ⟶ 0)
    (M.vertex x).property isFibrant_zero
  refine M.isZero_of_homotopy_id_zero_of_property ⟨0, isZero_zero _, isFibrant_zero⟩ ⟨?_⟩
  exact e.homotopyHomInvId.symm.trans (Homotopy.ofEq (by rw [he, zero_comp]))

/-- The comparison of HA 1.3.5.15, retaining the strict map on every simplex and
the adjunction with the inclusion of all fibrant complexes. -/
private theorem derivedLocalizationComparison
    (D : (chainComplexDGCategory A).NerveModel) :
    ∃ (g : CategoryTheory.nerve (ChainComplex A ℤ) ⟶ D.toSSet)
      (j : M.toSSet ⟶ D.toSSet) (L : D.toSSet ⟶ M.toSSet),
      (∀ (n : ℕ) (s : ComposableArrows (ChainComplex A ℤ) n),
        (D.equiv n (g.app (op ⦋n⦌) s)).1 =
          ofComposableArrows (chainComplexUnderlyingCategory A).equiv s) ∧
      (∀ (n : ℕ) (s : M.toSSet _⦋n⦌),
        (D.equiv n (j.app (op ⦋n⦌) s)).1 = ofInduced (M.equiv n s).1) ∧
      Mono j ∧ SimplicialMap.IsFullyFaithful j ∧ IsQuasicategoryLeftAdjoint L j ∧
      IsLocalizationAt (fun _ _ e => QuasiIso
        (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)) (g ≫ L) := by
  let U := chainComplexUnderlyingCategory A
  obtain ⟨φ, hφ, -⟩ := D.exists_nerve_iso_strictSubcomplex U.equiv U.equiv_id
    (fun _ _ _ => U.equiv_comp)
  obtain ⟨j, L, hj, hm, hf, ha⟩ := exists_derivedLocalization.{w} (fun _ => Iff.rfl) M D
  exact ⟨φ.hom ≫ D.strictSubcomplex.ι, j, L, hφ, hj, hm, hf, ha,
    isLocalizationAt_quasiIso_nerve_comp_leftAdjoint.{w} (M := M) (M' := D)
      (fun _ => Iff.rfl) hj hf ha hφ⟩

open HomotopicalAlgebra HigherAlgebra.Localization

/-- Restrict to the source used by HA 1.3.4.22 and 1.3.4.24. Every complex
is cofibrant in the injective model structure. -/
private theorem cofibrantDerivedLocalization [HomotopicalAlgebra.ModelCategory (ChainComplex A ℤ)]
    (hc : cofibrations (ChainComplex A ℤ) = MorphismProperty.monomorphisms _)
    (hw : weakEquivalences (ChainComplex A ℤ) = HomologicalComplex.quasiIso A (.down ℤ)) :
    ∃ L : CategoryTheory.nerve (CofibrantObject (ChainComplex A ℤ)) ⟶ M.toSSet,
      IsLocalizationAt (fun _ _ e => WeakEquivalence
        (ComposableArrows.hom (C := CofibrantObject (ChainComplex A ℤ)) (n := 1) e.edge)) L := by
  have := M.quasicategory
  obtain ⟨g, j, L, -, -, -, -, -, h⟩ :=
    derivedLocalizationComparison.{w} M (chainComplexDGCategory A).nerveModel
  have hcof (X : ChainComplex A ℤ) : IsCofibrant X := by
    rw [isCofibrant_iff, cofibration_iff, hc]
    exact inferInstanceAs (Mono (initial.to X))
  let U : CofibrantObject (ChainComplex A ℤ) ⥤ ChainComplex A ℤ := CofibrantObject.ι
  let V : ChainComplex A ℤ ⥤ CofibrantObject (ChainComplex A ℤ) :=
    { obj := fun X => ⟨X, hcof X⟩
      map := fun f => ObjectProperty.homMk f }
  have : IsIso (nerveMap U) := ⟨nerveMap V, rfl, rfl⟩
  refine ⟨_, isLocalizationAt_comp (isLocalizationAt_of_isIso (nerveMap U)) h
    (fun _ _ _ hf => hf.elim) (fun x y e he => ?_) (fun x y e he => ?_)⟩
  · rw [weakEquivalence_iff] at he
    change weakEquivalences (ChainComplex A ℤ)
      (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) (e.map (nerveMap U)).edge) at he
    rw [hw] at he
    exact he
  · refine ⟨_, _, e.map (nerveMap V), ?_, rfl⟩
    rw [weakEquivalence_iff]
    change weakEquivalences (ChainComplex A ℤ)
      (ComposableArrows.hom (C := ChainComplex A ℤ) (n := 1) e.edge)
    rw [hw]
    exact he

/-- The strict filtered diagrams in the proof of HA 1.3.5.21(3). The same
localization serves for every small filtered shape and every colimit cocone. -/
private theorem derivedFilteredColimitComparison :
    ∃ m : HomotopicalAlgebra.ModelCategory (ChainComplex A ℤ), letI := m
      cofibrations (ChainComplex A ℤ) = MorphismProperty.monomorphisms _ ∧
      weakEquivalences (ChainComplex A ℤ) = HomologicalComplex.quasiIso A (.down ℤ) ∧
      IsCombinatorialModelCategory.{w} (ChainComplex A ℤ) ∧
      ∃ L : CategoryTheory.nerve (CofibrantObject (ChainComplex A ℤ)) ⟶ M.toSSet,
        IsLocalizationAt (fun _ _ e => WeakEquivalence
          (ComposableArrows.hom (C := CofibrantObject (ChainComplex A ℤ)) (n := 1) e.edge)) L ∧
        ∀ (I : Type w) [SmallCategory I] [CategoryTheory.IsFiltered I]
          (F : I ⥤ CofibrantObject (ChainComplex A ℤ)) (c : Cocone F),
          IsColimit (CofibrantObject.ι.mapCocone c) →
          (∀ n : ℤ, Nonempty (IsColimit ((HomologicalComplex.homologyFunctor A (.down ℤ) n).mapCocone
            (CofibrantObject.ι.mapCocone c)))) ∧
          IsColimitDiagram (nerveCoconeDiagram
            ((AsSmall.up : CofibrantObject (ChainComplex A ℤ) ⥤
              AsSmall.{w} (CofibrantObject (ChainComplex A ℤ))).mapCocone
              (c.whisker (AsSmall.down : AsSmall.{max u v} I ⥤ I))) ≫
            (nerveAsSmallIso.{max u v, v, w} (CofibrantObject (ChainComplex A ℤ))).inv ≫
              SSet.uliftFunctor.{w, max u v}.map L) := by
  obtain ⟨m, hc, hw, -, -, hA⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun n => ⟨n + 1, by simp⟩)
  obtain ⟨L, hL⟩ := cofibrantDerivedLocalization.{w} M hc hw
  refine ⟨m, hc, hw, hA, L, hL, ?_⟩
  intro I _ _ F c hcolim
  constructor
  · intro n
    have := preservesColimitsOfShape_homologyFunctor A (.down ℤ) I n
    exact ⟨isColimitOfPreserves _ hcolim⟩
  have := M.quasicategory
  let := hA.isLocallyPresentable
  apply (isHomotopyColimit_iff_isColimitDiagram hA c hL).1
  obtain ⟨G, G', _, _, -, -, hG, hG'⟩ := hA.exists_generators
  obtain ⟨R⟩ := exists_projectiveCofibrantReplacement hG hG' (F ⋙ CofibrantObject.ι)
  refine ⟨R, ?_⟩
  rw [weakEquivalence_iff, hw]
  have := isStableUnderColimitsOfShape_quasiIso A (.down ℤ) I
  refine MorphismProperty.IsStableUnderColimitsOfShape.condition
    _ _ _ _ (colimit.isColimit R.diagram) hcolim R.hom ?_ _ (R.ι_comparison _)
  rw [← hw]
  exact R.weakEquivalence

/-- HA 1.3.5.21(1). Apply HA 1.3.4.22 to the injective model and the localization
of cofibrant complexes from HA 1.3.5.15. -/
theorem grothendieckDerivedPresentable :
    IsPresentableQuasicategory.{w, max u v} M.toSSet := by
  have := M.quasicategory
  obtain ⟨m, -, -, hA, L, hL, -⟩ := derivedFilteredColimitComparison.{w} M
  exact combinatorialModelUnderlyingPresentable.{w, v, max u v} _ hA M.toSSet L hL

/-- If the coconnective objects of the derived nerve are closed under countable
coproducts, its homological t-structure is right complete. -/
theorem grothendieckDerivedRightCompleteOfCountableCoproducts :
    let coconnective : ObjectProperty M.toSSet.HomotopyCategory :=
      fun X => ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
        ∀ k > 0, Limits.IsZero ((M.vertex x).obj.homology k)
    (∀ (J : Type (max u v)) [Countable J]
      (p : simplicialJoin ((SimplicialObject.const (Type (max u v))).obj J)
        (Δ[0] : SSet.{max u v}) ⟶ M.toSSet),
      IsColimitDiagram p →
        SSet.Subcomplex.range (simplicialJoinInl _ _ ≫ p) ≤ fullSubcategory M.toSSet coconnective →
        SSet.Subcomplex.range p ≤ fullSubcategory M.toSSet coconnective) →
    IsRightComplete (fun X => ∃ x : M.toSSet _⦋0⦌, SSet.HomotopyCategory.mk x = X ∧
      ∀ k < 0, Limits.IsZero ((M.vertex x).obj.homology k)) := by
  intro coconnective hc
  obtain ⟨hQ, hStable, hT⟩ := grothendieckDerivedTStructure.{w, v, u} M
  refine (hT.isRightComplete_iff hStable (fun J _ q => ?_) (fun _ _ => hc _)).2
    (isZero_of_all_coconnective_shifts M)
  let K : SSet.{max u v} := (SimplicialObject.const (Type (max u v))).obj J
  have : FunctorToTypes.Small.{w} K := fun _ => Countable.toSmall J
  obtain ⟨p, hp, hColimit⟩ := (grothendieckDerivedPresentable.{w} M).2 q
  exact ⟨p, hColimit, hp⟩

open SSet.HomotopyCategory (mk)

/-- On passing to the homotopy category, the given coproduct is a retract of
a fibrant replacement of the ordinary direct sum. The retraction suffices
because we only need vanishing of homology. -/
private theorem homology_zero_of_cofan {J : Type (max u v)} [Countable J]
    (x : J → M.toSSet _⦋0⦌) (y : M.toSSet _⦋0⦌)
    (l : ∀ j, mk (x j) ⟶ mk y) (hl : IsColimit (Cofan.mk (mk y) l))
    (n : ℤ) (hx : ∀ j, Limits.IsZero ((M.vertex (x j)).obj.homology n)) :
    Limits.IsZero ((M.vertex y).obj.homology n) := by
  have : Small.{w} J := Countable.toSmall J
  let e := Discrete.equivalence (equivShrink.{w} J).symm
  have : HasColimitsOfShape (Discrete J) A := hasColimitsOfShape_of_equivalence e
  have : HasExactColimitsOfShape (Discrete J) A :=
    HasExactColimitsOfShape.of_domain_equivalence A e
  let X (j : J) := (M.vertex (x j)).obj
  let Y := (M.vertex y).obj
  have hsum : Limits.IsZero ((∐ X).homology n) := by
    have := preservesColimitsOfShape_homologyFunctor A (.down ℤ) (Discrete J) n
    exact (isColimitOfPreserves (HomologicalComplex.homologyFunctor A (.down ℤ) n)
      (colimit.isColimit (Discrete.functor X))).isZero_pt (Functor.isZero _ fun j => hx j.as)
  obtain ⟨m, hc, hw, hf, -, -⟩ :=
    exists_injectiveModelStructure.{w} A (c := .down ℤ) (fun i => ⟨i + 1, by simp⟩)
  let d := MorphismProperty.factorizationData (trivialCofibrations (ChainComplex A ℤ))
    (fibrations (ChainComplex A ℤ)) (0 : ∐ X ⟶ 0)
  have hi : (cofibrations (ChainComplex A ℤ) ⊓ weakEquivalences _) d.i := d.hi
  rw [hc, hw] at hi
  have hZ : isFibrant d.Z := by
    have hp : fibrations (ChainComplex A ℤ) d.p := d.hp
    rw [Subsingleton.elim d.p (0 : d.Z ⟶ 0)] at hp
    exact (congrFun (congrFun (congrFun hf d.Z) 0) 0).mp hp
  have hZn : Limits.IsZero (d.Z.homology n) := by
    have : QuasiIso d.i := hi.2
    exact hsum.of_iso (asIso (HomologicalComplex.homologyMap d.i n)).symm
  obtain ⟨F, _, _, -, hobj, him, -⟩ := M.exists_functor_homotopyCategory_of_chainComplexes
  let Q := HomotopyCategory.quotient A (.down ℤ)
  obtain ⟨z, hz⟩ := (him d.Z).2 hZ
  let a (j : J) : X j ⟶ Y :=
    Q.preimage (eqToHom (hobj (x j)).symm ≫ F.map (l j) ≫ eqToHom (hobj y))
  have : HasLiftingProperty d.i (0 : Y ⟶ 0) := (M.vertex y).property _ hi
  have sq : CommSq (Sigma.desc a) d.i (0 : Y ⟶ 0) 0 := ⟨by simp⟩
  let b (j : J) : mk (x j) ⟶ z :=
    F.preimage (eqToHom (hobj (x j)) ≫ Q.map (Sigma.ι X j ≫ d.i) ≫ eqToHom hz.symm)
  let r : z ⟶ mk y :=
    F.preimage (eqToHom hz ≫ Q.map sq.lift ≫ eqToHom (hobj y).symm)
  have hr : Cofan.IsColimit.desc hl b ≫ r = 𝟙 (mk y) := by
    refine Cofan.IsColimit.hom_ext hl _ _ fun j => ?_
    rw [← Category.assoc, Cofan.IsColimit.fac]
    change b j ≫ r = l j ≫ 𝟙 _
    rw [Category.comp_id]
    apply F.map_injective
    simp only [b, r, F.map_comp, Functor.map_preimage, Category.assoc,
      eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← Q.map_comp_assoc, Category.assoc, sq.fac_left, Sigma.ι_comp_desc]
    simp [a, Q]
  let H : HomotopyCategory A (.down ℤ) ⥤ A :=
    CategoryTheory.Quotient.lift _ (HomologicalComplex.homologyFunctor A (.down ℤ) n)
      fun _ _ _ _ ⟨ht⟩ => ht.homologyMap_eq n
  have hz' : Limits.IsZero ((F ⋙ H).obj z) := by
    change Limits.IsZero (H.obj (F.obj z))
    rw [hz]
    exact hZn
  have hy : Limits.IsZero ((F ⋙ H).obj (mk y)) := by
    rw [Limits.IsZero.iff_id_eq_zero, ← (F ⋙ H).map_id, ← hr, (F ⋙ H).map_comp,
      hz'.eq_of_tgt ((F ⋙ H).map (Cofan.IsColimit.desc hl b)) 0, zero_comp]
  change Limits.IsZero (H.obj (F.obj (mk y))) at hy
  rw [hobj] at hy
  exact hy

open HigherToposTheory.SiteSheafUniversalProperty

/-- HA 1.3.5.21(3), right completeness. The coproduct cone in the supplied
nerve induces a coproduct cofan in its homotopy category. -/
theorem grothendieckDerivedRightComplete :
    IsRightComplete (fun X => ∃ x : M.toSSet _⦋0⦌, mk x = X ∧
      ∀ k < 0, Limits.IsZero ((M.vertex x).obj.homology k)) := by
  have := M.quasicategory
  apply grothendieckDerivedRightCompleteOfCountableCoproducts.{w} M
  intro J _ p hp hbase
  let P : ObjectProperty M.toSSet.HomotopyCategory :=
    fun X => ∃ x : M.toSSet _⦋0⦌, mk x = X ∧
      ∀ k > 0, Limits.IsZero ((M.vertex x).obj.homology k)
  have hb (j : J) := (mem_fullSubcategory_obj_zero P _).1 (hbase _ ⟨j, rfl⟩)
  refine range_le_fullSubcategory_of_vertices P p fun t => ?_
  obtain ⟨j, rfl⟩ | ⟨t, rfl⟩ := simplicialJoin_vertex_mem_range _ _ t
  · exact hb j
  obtain rfl : t = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{max u v})) :=
    SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)
  change P (mk (colimitConeApex p))
  rw [← colimitConeApex_toCoproductDiagram (Equiv.refl J) p]
  let q := toCoproductDiagram (Equiv.refl J) p
  obtain ⟨hl⟩ := (isCoproductDiagram_toCoproductDiagram (Equiv.refl J) p hp).nonempty_isColimit_cofan
  refine ⟨colimitConeApex q, rfl, fun n hn =>
    homology_zero_of_cofan.{w} M _ _ _ hl n fun j => ?_⟩
  have hj : P (mk ((colimitConeDiagram q).app (op ⦋0⦌) (discreteVertex j))) := by
    unfold colimitConeDiagram q toCoproductDiagram
    rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc]
    exact hb _
  obtain ⟨x, he, hx⟩ := hj
  rw [← SSet.HomotopyCategory.objEquiv.symm.injective he]
  exact hx n hn

end HABook
