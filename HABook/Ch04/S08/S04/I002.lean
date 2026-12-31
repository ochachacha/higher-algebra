module

public import HASpec.Ch04.S08.S04.I002
public import HigherAlgebra.Operad.InfinityOperad
public import HigherToposTheory.Chapter5.SmallFilteredPosets
public import HigherToposTheory.Chapter5.FilteredStageUnion
public import HigherToposTheory.Chapter1.SimplicialNerveHomotopyCategory
import all HigherToposTheory.Chapter5.CocompletionInclusionAdjoint
import all HigherToposTheory.Chapter5.PresheafPresentability
import all HigherToposTheory.Chapter5.LiteralColimitPreservingPresentability
import all HigherToposTheory.Chapter6.CompactObjectsEssentiallySmall
import HigherToposTheory.Chapter5.AccessibleFunctorQuasicategories
import HigherToposTheory.Chapter5.CompactEssentiallySmall
import HigherToposTheory.Chapter5.AccessibleCompactRestriction
import HigherToposTheory.Chapter5.SiftedPresheafGeneration
import HigherToposTheory.Chapter4.FullSubcategoryFactorization
import LeanFormalizations.Quasicategories.CategoricalInverses
import LeanFormalizations.Quasicategories.FilteredUniverseTransfer
import HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.Product
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherToposTheory.Chapter3.OppositeDiagramNotation
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness
import all HigherToposTheory.Chapter5.KappaSmallLimitsOfSmallSpaces
import HigherToposTheory.Chapter5.SmallQuasicategoryExhaustion
import HigherToposTheory.Chapter6.CartesianEdgeColimits
import HigherToposTheory.Chapter5.PointwiseColimitDiagrams
import LeanFormalizations.Quasicategories.SimplicialCardinalPresentability
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness
import Mathlib.AlgebraicTopology.SimplicialSet.SubcomplexEvaluation
import Mathlib.Order.TransfiniteIteration

/-!
# HA Lemma 4.8.4.2

The mapping complexes of the coherent nerve have small models, using the
cores of the categories of colimit-preserving functors. Evaluation from such
a functor category preserves the specified colimits in both variables. The
reviewed projection is an ∞-operad, and a coCartesian fibration structure
on that projection supplies the binary tensor functor.
For accessibility, we construct small subquasicategories closed under
chosen colimit cones and the boundary fillers witnessing their universality.
The stages give an ambient filtered colimit. The full subcategory on bounded
objects is essentially small, giving a criterion for presentability of the
restricted nerve.
-/

public section

open CategoryTheory CartesianMonoidalCategory EnrichedCategory HigherAlgebra HigherToposTheory
open Limits MonoidalCategory MonoidalClosed Opposite SSet
open Ch04S08S04I002Helpers CocompletionInclusionAdjoint ColimitPreservingBifunctors
open PresentableFibrations
open LeanFormalizations.Quasicategories (quasicategory_ulift_iff)
open scoped Simplicial

universe u v

namespace HABook

/-- The mapping spaces of the category of small quasicategories with `𝒦`-colimits
are essentially small. -/
theorem catInfinityColimit_isLocallySmall (𝒦 : ObjectProperty SSet.{u}) :
    IsLocallySmallQuasicategory.{u, u + 1} (catInfinityColimit.{u} 𝒦) := by
  let C := catInfinityColimitSimplicial 𝒦
  let : (simplicialNerveFunctor.obj C).Quasicategory := quasicategory_catInfinityColimit 𝒦
  intro x y
  let X := coherentNerveVertexEquiv C x
  let Y := coherentNerveVertexEquiv C y
  let H : SSet.{u + 1} := X ⟶[SSet.{u + 1}] Y
  let e := colimitPreservingHomIso 𝒦 X.1 Y.1
  have hsmall : FunctorToTypes.Small.{u} H := fun n ↦
    small_of_injective (f := fun a : H.obj n ↦ (e.hom.app n a).down)
      (ULift.down_injective.comp (e.app n).toEquiv.injective)
  let : H.KanComplex := kanComplex_colimitPreservingHom 𝒦 X.1 Y.1
  exact ⟨H, hsmall, inferInstance, homToRightMappingSpace x y,
    simplicialGeometricWeakEquivalences_of_homotopyInverse
      (hasSimplicialHomotopyInverse_homToRightMappingSpace x y)⟩

/-- The category of `𝒦)-colimit-preserving functors from `C` to `E`, as an object of
`Cat∞(𝒦)`. -/
@[expose] def colimitPreservingFunctorObject {𝒦 : ObjectProperty SSet.{u}}
    (C E : ColimitQuasicategory 𝒦) : ColimitQuasicategory 𝒦 := by
  let : E.1.1.Quasicategory := E.1.2
  let : ((ihom C.1.1).obj E.1.1).Quasicategory := quasicategory_ihom _ _
  exact ⟨⟨functorsPreservingColimits 𝒦 C.1.1 E.1.1, fullSubcategory_quasicategory _⟩,
    admitsColimitsIndexedBy_functorsPreservingColimits E.2⟩

/-- Evaluation at a functor and evaluation at an object both preserve the specified colimits. -/
theorem colimitPreservingFunctorObject_eval {𝒦 : ObjectProperty SSet.{u}}
    (C E : ColimitQuasicategory 𝒦) :
    PreservesColimitsSeparatelyIndexedBy 𝒦
      (uncurry (functorsPreservingColimits 𝒦 C.1.1 E.1.1).ι :
        C.1.1 ⊗ (colimitPreservingFunctorObject C E).1.1 ⟶ E.1.1) := by
  let : E.1.1.Quasicategory := E.1.2
  let F := functorsPreservingColimits 𝒦 C.1.1 E.1.1
  change PreservesColimitsSeparatelyIndexedBy 𝒦 (uncurry F.ι : C.1.1 ⊗ (F : SSet.{u}) ⟶ E.1.1)
  constructor
  · intro f
    rw [sliceLeft_uncurry]
    exact (mem_fullSubcategory_obj_zero _ _).1 f.property
  · intro c J hJ q hq
    rw [sliceRight_uncurry]
    exact (isColimitDiagram_functorsPreservingColimits_iff_pointwise E.2 hJ q).1 hq c

private def asLibraryOperad {O : Type v}
    {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
    (S : SimplicialOperadData O Mul) : SimplicialColoredOperad O Mul where
  one := S.one
  comp := S.comp
  map_comp := S.map_comp
  comp_one := S.comp_one
  one_comp := S.one_comp
  assoc := S.assoc

section

variable {O : Type v} {Mul : ∀ (I : Type v) [Finite I], (I → O) → O → SSet.{v}}
  (S : SimplicialOperadData O Mul)

private noncomputable abbrev toLibraryObj (A : OperadObj S) : (asLibraryOperad S).Operators :=
  ⟨A.base, A.color⟩

private theorem libraryId (A : OperadObj S) :
    operadMapId S A = SimplicialColoredOperad.Operators.id (toLibraryObj S A) := by
  refine NatTrans.ext (funext fun n ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_)
  exact (SimplicialColoredOperad.Operators.id_app (toLibraryObj S A) n z).symm

private theorem libraryComp (A B D : OperadObj S) :
    operadMapComp S A B D =
      SimplicialColoredOperad.Operators.comp (toLibraryObj S A) (toLibraryObj S B) (toLibraryObj S D) :=
  rfl

private noncomputable def toLibrary : operadSmallSimplicialCat S ⟶ (asLibraryOperad S).operators where
  obj := toLibraryObj S
  map _ _ := 𝟙 _
  map_id A := (Category.comp_id _).trans (libraryId S A)
  map_comp A B D := by
    change operadMapComp S A B D ≫ 𝟙 _ =
      (𝟙 (operadMapSSet S A B) ⊗ₘ 𝟙 (operadMapSSet S B D)) ≫ _
    rw [Category.comp_id, tensorHom_id, MonoidalCategory.id_whiskerRight]
    exact (libraryComp S A B D).trans (Category.id_comp _).symm

private noncomputable abbrev fromLibraryObj (A : (asLibraryOperad S).Operators) : OperadObj S :=
  ⟨A.1, A.2⟩

private noncomputable def fromLibrary : (asLibraryOperad S).operators ⟶ operadSmallSimplicialCat S where
  obj := fromLibraryObj S
  map _ _ := 𝟙 _
  map_id A := (Category.comp_id _).trans (libraryId S (fromLibraryObj S A)).symm
  map_comp A B D := by
    change SimplicialColoredOperad.Operators.comp A B D ≫ 𝟙 _ =
      (𝟙 (SimplicialColoredOperad.Operators.Map A B) ⊗ₘ
        𝟙 (SimplicialColoredOperad.Operators.Map B D)) ≫ _
    rw [Category.comp_id, tensorHom_id, MonoidalCategory.id_whiskerRight]
    exact (libraryComp S (fromLibraryObj S A) (fromLibraryObj S B) (fromLibraryObj S D)).symm.trans
      (Category.id_comp _).symm

private noncomputable def operatorsIso : operadSmallSimplicialCat S ≅ (asLibraryOperad S).operators where
  hom := toLibrary S
  inv := fromLibrary S
  hom_inv_id := EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ Category.id_comp _
  inv_hom_id := EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun _ _ ↦ Category.id_comp _

private theorem operadForget_eq :
    (operatorsIso S).hom ≫ (asLibraryOperad S).forget = operadForget S := by
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun A B ↦ ?_
  change (𝟙 (operadMapSSet S A B) ≫ (operadForget S).map A B) ≫ 𝟙 _ =
    (operadForget S).map A B
  exact (Category.comp_id _).trans (Category.id_comp _)

private theorem comparison_over_base :
    (simplicialNerveFunctor.mapIso (operatorsIso S)).hom ≫ (asLibraryOperad S).operadicNerveProjection =
      operadicNerveProj S := by
  change simplicialNerveFunctor.map (operatorsIso S).hom ≫
      (simplicialNerveFunctor.map (asLibraryOperad S).forget ≫ _) =
    simplicialNerveFunctor.map (operadForget S) ≫ _
  rw [← Category.assoc, ← Functor.map_comp, operadForget_eq]

private theorem frozenProjection_isInfinityOperad (h : (asLibraryOperad S).IsFibrant) :
    ∃ _ : (operadicNerve S).Quasicategory, Operad.IsInfinityOperad (operadicNerveProj S) := by
  let S' := asLibraryOperad S
  let : S'.operadicNerve.Quasicategory := h.quasicategory_operadicNerve
  let q := S'.operadicNerveProjection
  let e := simplicialNerveFunctor.mapIso (operatorsIso S)
  have sq : IsPullback e.hom (operadicNerveProj S) q (𝟙 _) :=
    IsPullback.of_horiz_isIso ⟨(comparison_over_base S).trans (Category.comp_id _).symm⟩
  obtain ⟨hq, hOperad, _, _⟩ :=
    h.isInfinityOperad_operadicNerveProjection.of_isPullback_nerve sq Operad.isInfinityOperad_id
  refine ⟨hq, ?_⟩
  have hComp : operadicNerveProj S ≫ 𝟙 _ = operadicNerveProj S := Category.comp_id _
  exact hComp ▸ hOperad

end

private theorem sharpVertexFunctor_eq {I : Type (u + 1)}
    {X : I → SmallQuasicategory.{u}} {Y : SmallQuasicategory.{u}}
    (v : (MarkedSSet.sharpMap (prodMarked I X) (smallQuasicategoryMarkedValue Y) :
      SSet.{u + 1}) _⦋0⦌) :
    sharpVertexFunctor v = (functionSpaceVertexEquiv _ _).symm
      ((MarkedSSet.sharpMapIncl (prodMarked I X) (smallQuasicategoryMarkedValue Y)).app _ v) := by
  let A := prodMarked I X
  let B := smallQuasicategoryMarkedValue Y
  let C : SSet.{u + 1} := Δ[0]
  let z : C _⦋0⦌ := stdSimplex.obj₀Equiv.symm 0
  let F : C ⟶ (ihom A.obj).obj B.obj :=
    SSet.yonedaEquiv.symm v ≫ MarkedSSet.sharpMapIncl A B
  calc
    sharpVertexFunctor v = sliceLeft (uncurry F) z := by
      change lift (stdSimplex.isTerminalObj₀.from A.obj) (𝟙 A.obj) ≫
        ((β_ C A.obj).hom ≫ uncurry F) = _
      rw [sliceLeft, ← Category.assoc]
      rfl
    _ = (functionSpaceVertexEquiv _ _).symm (F.app _ z) := sliceLeft_uncurry F z
    _ = _ := by
      congr 1
      have hz : z = SSet.yonedaEquiv (𝟙 C) :=
        stdSimplex.obj₀Equiv.injective ((Fin.eq_zero _).trans (Fin.eq_zero _).symm)
      rw [show F.app (op ⦋0⦌) z = SSet.yonedaEquiv F by
        rw [hz, ← SSet.yonedaEquiv_comp, Category.id_comp],
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

set_option maxHeartbeats 1000000 in
private theorem kanComplex_colimitMulSubcomplex (𝒦 : ObjectProperty SSet.{u})
    (I : Type (u + 1)) (X : I → ColimitQuasicategory 𝒦) (Y : ColimitQuasicategory 𝒦) :
    (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).KanComplex := by
  let A := prodMarked I (fun i ↦ cqVal (X i))
  let B := smallQuasicategoryMarkedValue (cqVal Y)
  let : B.obj.Quasicategory := (quasicategory_ulift_iff Y.1.1).2 Y.1.2
  have hB : B = equivalenceMarking B.obj :=
    eq_equivalenceMarking B MarkedSSet.mem_naturalQuasicategory_marked_iff
  let : (MarkedSSet.sharpMap A B : SSet.{u + 1}).KanComplex :=
    hB.symm ▸ kanComplex_sharpMap_equivalenceMarking A B.obj
  apply HigherAlgebra.SimplicialSet.kanComplex_fullSubcategory
  intro s t e
  have h : AreHomotopic (sharpVertexFunctor s) (sharpVertexFunctor t) := by
    let : IsGroupoid ((MarkedSSet.sharpMap A B : SSet.{u + 1}).HomotopyCategory) :=
      HigherToposTheory.homotopyCategory_isGroupoid_of_kanComplex
    let incl := MarkedSSet.sharpMapIncl A B
    have he : IsIso (HomotopyCategory.homMk e) := IsGroupoid.all_isIso _
    rw [sharpVertexFunctor_eq, sharpVertexFunctor_eq, AreHomotopic,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv,
      functorSimplicialSetVertexEquiv_symm_eq_functionSpaceVertexEquiv]
    simp only [Equiv.apply_symm_apply]
    exact ⟨(mapHomotopyCategory incl).mapIso (asIso (HomotopyCategory.homMk e))⟩
  constructor
  · intro hs i x
    exact (hs i x).of_areHomotopic (h.comp_left _)
  · intro ht i x
    exact (ht i x).of_areHomotopic (h.symm.comp_left _)

private theorem tensorFunctorComparison {X O : SSet.{v}} (p : X ⟶ O)
    {J : Type v} {T U : O _⦋0⦌} {T' : J → O _⦋0⦌}
    (g : ∀ j, Edge T (T' j)) (f : Edge T U)
    (G : (∏ᶜ fun j ↦ strictFiber p (T' j)) ⟶ strictFiber p U) :
    Ch04S08S04I002Helpers.IsTensorFunctor p g f G ↔ Operad.IsTensorFunctor p g f G := by
  constructor
  · rintro ⟨F, L, hF, hL, h⟩
    choose H h₀ h₁ hproj hc using hF
    obtain ⟨HL, hL₀, hL₁, hLproj, hLc⟩ := hL
    exact ⟨F, L, fun i ↦ ⟨H i, h₀ i, h₁ i, hproj i, hc i⟩, ⟨HL, hL₀, hL₁, hLproj, hLc⟩, h⟩
  · rintro ⟨F, L, hF, ⟨HL, hL₀, hL₁, hLproj, hLc⟩, h⟩
    refine ⟨F, L, ?_, ⟨HL, hL₀, hL₁, hLproj, hLc⟩, h⟩
    intro i
    obtain ⟨H, h₀, h₁, hproj, hc⟩ := hF i
    exact ⟨H, h₀, h₁, hproj, hc⟩

/-- The operadic nerve in the reviewed statement is an ∞-operad. -/
theorem catInfinityColimit_isInfinityOperad (𝒦 : ObjectProperty SSet.{u}) :
    ∃ _ : (operadicNerve (catInfinityColimitOperad 𝒦)).Quasicategory,
      Operad.IsInfinityOperad (operadicNerveProj (catInfinityColimitOperad 𝒦)) :=
  frozenProjection_isInfinityOperad _ fun I _ X Y ↦ kanComplex_colimitMulSubcomplex 𝒦 I X Y

/-- A coCartesian fibration structure on the reviewed projection supplies its binary tensor. -/
theorem catInfinityColimit_existsTensorFunctor (𝒦 : ObjectProperty SSet.{u})
    (hCo : IsCocartesianFibration (operadicNerveProj (catInfinityColimitOperad 𝒦))) :
    let p := operadicNerveProj (catInfinityColimitOperad 𝒦)
    let F := strictFiber p (ComposableArrows.mk₀ (FinitePointed.obj.{u + 1} 1))
    let ρEdges := fun i : ULift.{u + 1} (Fin 2) ↦
      nerve.edgeMk (ρFin (FinitePointed.obj.{u + 1} 2) i)
    let mulEdge := nerve.edgeMk (toOneFin (FinitePointed.obj.{u + 1} 2))
    ∃ G : (∏ᶜ fun _ : ULift.{u + 1} (Fin 2) ↦ F) ⟶ F,
      Ch04S08S04I002Helpers.IsTensorFunctor p ρEdges mulEdge G := by
  obtain ⟨hq, hOp⟩ := catInfinityColimit_isInfinityOperad 𝒦
  let : (operadicNerve (catInfinityColimitOperad 𝒦)).Quasicategory := hq
  obtain ⟨G, hG⟩ := Operad.isInfinityOperad_id.exists_isTensorFunctor hCo
    (by simpa only [Category.comp_id] using hOp)
    (Operad.isDirectSum_edgeMk_ρ (FinitePointed.obj.{u + 1} 2))
    (nerve.edgeMk (toOneFin (FinitePointed.obj.{u + 1} 2)))
  exact ⟨G, (tensorFunctorComparison _ _ _ G).2 hG⟩

open LeanFormalizations.Quasicategories (IsKappaSmall isCardinalPresentable_of_isKappaSmall)
open scoped CategoryTheory.Prod

namespace ColimitExhaustion

/-- Iterate a size-preserving enlargement. Every small test diagram in the
union already lands in a stage whose enlargement still lies in the union. -/
private theorem iterate {C : SSet.{u}} {κ τ : Cardinal.{u}} [Fact κ.IsRegular]
    [Fact τ.IsRegular] (hlt : κ < τ) (A : C.Subcomplex) (hA : IsKappaSmall A.toSSet τ)
    (step : C.Subcomplex → C.Subcomplex) (hle : ∀ X, X ≤ step X)
    (hstep : ∀ X, IsKappaSmall X.toSSet τ → IsKappaSmall (step X).toSSet τ) :
    ∃ B : C.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet τ ∧
      ∀ {L : SSet.{u}}, IsKappaSmall L κ → ∀ f : L ⟶ B.toSSet,
        ∃ (X : C.Subcomplex) (g : L ⟶ X.toSSet), IsKappaSmall X.toSSet τ ∧
          step X ≤ B ∧ g ≫ X.ι = f ≫ B.ι := by
  have hκ : κ.IsRegular := Fact.out
  let : Nonempty κ.ord.ToType := Cardinal.nonempty_ord_toType hκ.ne_zero
  let : NoMaxOrder κ.ord.ToType := Cardinal.noMaxOrder hκ.aleph0_le
  let stages := fun j : κ.ord.ToType ↦ supTransfiniteIterate step j A
  have hm : Monotone stages := supTransfiniteIterate_monotone _ hle
  have hj : HasCardinalLT κ.ord.ToType τ := by
    simpa [hasCardinalLT_iff_cardinal_mk_lt] using hlt
  have hs (j : κ.ord.ToType) : IsKappaSmall (stages j).toSSet τ := by
    unfold stages
    induction j using SuccOrder.limitRecOn with
    | isMin j h => rwa [supTransfiniteIterate_of_isMin _ _ h]
    | succ j _ ih => rw [supTransfiniteIterate_succ]; exact hstep _ ih
    | isSuccLimit j h ih =>
      rw [supTransfiniteIterate_limit _ _ h]
      exact IsKappaSmall.iSup _ (hj.of_injective _ Subtype.val_injective) fun k ↦ ih _ k.2
  let B := ⨆ j, stages j
  let : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
  refine ⟨B, ?_, IsKappaSmall.iSup stages hj hs, ?_⟩
  · exact le_trans (by simp [stages]) (le_iSup stages ⊥)
  intro L hL f
  let : IsCardinalPresentable L κ := isCardinalPresentable_of_isKappaSmall hL
  let c := Preorder.colimitCoconeOfIsLUB hm.functor (isLUB_iSup (f := stages))
  obtain ⟨j, g, hg⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ
    (isColimitOfPreserves Subcomplex.toSSetFunctor c.isColimit) f
  refine ⟨stages j, g, hs j, ?_, ?_⟩
  · simpa only [stages, supTransfiniteIterate_succ] using le_iSup stages (Order.succ j)
  · exact congrArg (· ≫ B.ι) hg

/-- Adjoin one witness per eligible input. The sharp cardinal bound controls
the number of inputs, independently of the size of the ambient category. -/
private theorem collect {C : SSet.{u}} {κ τ : Cardinal.{u}} [Fact τ.IsRegular]
    (hτ : Cardinal.aleph0 < τ) (hsharp : HasSharpCardinalBound κ τ)
    {J : Type u} (hJ : HasCardinalLT J τ) (L M : J → SSet.{u})
    (hL : ∀ j, IsKappaSmall (L j) κ) (hM : ∀ j, IsKappaSmall (M j) κ)
    (X Y : C.Subcomplex) (hX : IsKappaSmall X.toSSet τ) (hY : IsKappaSmall Y.toSSet τ)
    (R : ∀ j, (L j ⟶ X.toSSet) → (M j ⟶ C) → Prop) :
    ∃ Z : C.Subcomplex, Y ≤ Z ∧ IsKappaSmall Z.toSSet τ ∧
      ∀ j f, (∃ g, R j f g) → ∃ g, R j f g ∧ Subcomplex.range g ≤ Z := by
  let T (j : J) := {f : L j ⟶ X.toSSet // ∃ g, R j f g}
  let U := Σ j, T j
  have hU : HasCardinalLT U τ := hasCardinalLT_sigma T τ hJ fun j ↦
    (CardinalBoundedSections.smallHom hτ hsharp (hL j) hX).of_injective
      Subtype.val Subtype.val_injective
  let images (t : U) := Subcomplex.range t.2.property.choose
  have hs : IsKappaSmall (⨆ t, images t : C.Subcomplex).toSSet τ :=
    IsKappaSmall.iSup images hU fun t ↦
      LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi
        (Subcomplex.toRange t.2.property.choose) ((hM t.1).of_le hsharp.le)
  refine ⟨Y ⊔ ⨆ t, images t, le_sup_left, ?_, fun j f hf ↦
    ⟨hf.choose, hf.choose_spec, (le_iSup images ⟨j, f, hf⟩).trans le_sup_right⟩⟩
  let pair := fun b : Bool ↦ cond b Y (⨆ t, images t)
  have hp : (⨆ b, pair b) = Y ⊔ ⨆ t, images t := by simp [pair, iSup_bool_eq]
  rw [← hp]
  exact IsKappaSmall.iSup pair (hasCardinalLT_of_finite Bool τ hτ.le)
    (by rintro (_ | _); exact hs; exact hY)

private noncomputable abbrev boundaryConeVertex (K : SSet.{u}) (n : ℕ) :
    simplicialRightCone K ⟶ simplicialJoin K (∂Δ[n + 1] : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ (SSet.const
    (LeanFormalizations.Quasicategories.boundaryFirstVertex n) :
      (Δ[0] : SSet.{u}) ⟶ (∂Δ[n + 1] : SSet.{u})))

private noncomputable abbrev boundaryConeInclusion (K : SSet.{u}) (n : ℕ) :
    simplicialJoin K (∂Δ[n + 1] : SSet.{u}) ⟶ simplicialJoin K (Δ[n + 1] : SSet.{u}) :=
  simplicialJoinBifunctor.map (𝟙 K ×ₘ ∂Δ[n + 1].ι)

private def Enlarges {C : SSet.{u}} {I : Type u} (K : I → SSet.{u})
    (X Z : C.Subcomplex) : Prop :=
  Z.toSSet.Quasicategory ∧
  (∀ i (d : K i ⟶ X.toSSet), ∃ q : simplicialRightCone (K i) ⟶ C,
    (simplicialRightConeDiagram.app (K i) ≫ q = d ≫ X.ι ∧ IsColimitDiagram q) ∧
      Subcomplex.range q ≤ Z) ∧
  ∀ i n (f : simplicialJoin (K i) (∂Δ[n + 1] : SSet.{u}) ⟶ X.toSSet),
    IsColimitDiagram (boundaryConeVertex (K i) n ≫ f ≫ X.ι) →
    ∃ g : simplicialJoin (K i) (Δ[n + 1] : SSet.{u}) ⟶ C,
      boundaryConeInclusion (K i) n ≫ g = f ≫ X.ι ∧ Subcomplex.range g ≤ Z

private theorem advance {C : SSet.{u}} [C.Quasicategory] {I : Type u} (K : I → SSet.{u})
    (hC : AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) C)
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hI : HasCardinalLT I κ) (hK : ∀ i, IsKappaSmall (K i) κ) (X : C.Subcomplex) :
    ∃ Z : C.Subcomplex, X ≤ Z ∧
      (IsKappaSmall X.toSSet τ → IsKappaSmall Z.toSSet τ ∧ Enlarges K X Z) := by
  by_cases hX : IsKappaSmall X.toSSet τ
  · have hκ := (Fact.out : κ.IsRegular).aleph0_le
    have hτ := hκ.trans_lt hlt
    obtain ⟨Y, hXY, hY, hcone⟩ := collect hτ hsharp (hI.of_le hlt.le)
      K (fun i ↦ simplicialRightCone (K i)) hK
      (fun i ↦ IsKappaSmall.join hκ (hK i) (hasCardinalLT_of_finite (Δ[0] : SSet.{u}).N _ hκ))
      X X hX hX (fun i d q ↦
        simplicialRightConeDiagram.app (K i) ≫ q = d ≫ X.ι ∧ IsColimitDiagram q)
    have hJ := hasCardinalLT_prod hτ.le (hI.of_le hlt.le)
      (show HasCardinalLT ℕ τ by simpa [HasCardinalLT] using hτ)
    obtain ⟨W, hYW, hW, hfill⟩ := collect hτ hsharp hJ
      (fun j ↦ simplicialJoin (K j.1) (∂Δ[j.2 + 1] : SSet.{u}))
      (fun j ↦ simplicialJoin (K j.1) (Δ[j.2 + 1] : SSet.{u}))
      (fun j ↦ IsKappaSmall.join hκ (hK j.1) (hasCardinalLT_of_finite _ _ hκ))
      (fun j ↦ IsKappaSmall.join hκ (hK j.1) (hasCardinalLT_of_finite _ _ hκ))
      X Y hX hY (fun j f g ↦ boundaryConeInclusion (K j.1) j.2 ≫ g = f ≫ X.ι)
    obtain ⟨Z, hWZ, hZ, hq⟩ :=
      exists_isKappaSmall_quasicategory_subcomplex Fact.out hτ W hW
    refine ⟨Z, hXY.trans (hYW.trans hWZ), fun _ ↦ ⟨hZ, hq, ?_, ?_⟩⟩
    · intro i d
      obtain ⟨q, hq, hle⟩ := hcone i d (hC ⟨i, rfl⟩ (d ≫ X.ι))
      exact ⟨q, hq, hle.trans (hYW.trans hWZ)⟩
    · intro i n f hf
      obtain ⟨g, hg, hle⟩ := hfill (i, n) f
        ((CartesianEdgeColimits.isColimitDiagram_iff_boundaryExtension _).1 hf n (f ≫ X.ι) rfl)
      exact ⟨g, hg, hle.trans hWZ⟩
  · exact ⟨X, le_rfl, fun h ↦ (hX h).elim⟩

/-- HA 4.8.4.2, claim (∗). Every small simplicial subset is contained in
a small subquasicategory admitting the given colimits. Its inclusion both
preserves and reflects colimit diagrams of those shapes. -/
theorem exists_closed_subcomplex {C : SSet.{u}} [C.Quasicategory] {I : Type u}
    (K : I → SSet.{u}) (hC : AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) C)
    {κ τ : Cardinal.{u}} [Fact κ.IsRegular] [Fact τ.IsRegular]
    (hlt : κ < τ) (hsharp : HasSharpCardinalBound κ τ)
    (hI : HasCardinalLT I κ) (hK : ∀ i, IsKappaSmall (K i) κ)
    (A : C.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
    ∃ B : C.Subcomplex, A ≤ B ∧ IsKappaSmall B.toSSet τ ∧ B.toSSet.Quasicategory ∧
      AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) B.toSSet ∧
      ∀ i (q : simplicialRightCone (K i) ⟶ B.toSSet),
        IsColimitDiagram q ↔ IsColimitDiagram (q ≫ B.ι) := by
  choose step hle hstep using advance K hC hlt hsharp hI hK
  obtain ⟨B, hAB, hs, factor⟩ := iterate hlt A hA step hle (fun X h ↦ (hstep X h).1)
  have hκ := (Fact.out : κ.IsRegular).aleph0_le
  have hB : B.toSSet.Quasicategory := by
    constructor
    intro n i f hi hj
    obtain ⟨X, g, hX, hXB, hg⟩ := factor (hasCardinalLT_of_finite _ _ hκ) f
    let : (step X).toSSet.Quasicategory := (hstep X hX).2.1
    obtain ⟨t, ht⟩ := Quasicategory.hornFilling hi hj (g ≫ Subcomplex.homOfLE (hle X))
    refine ⟨t ≫ Subcomplex.homOfLE hXB, ?_⟩
    rw [← Category.assoc, ← ht, ← cancel_mono B.ι]
    exact hg.symm
  have reflect (i : I) (q : simplicialRightCone (K i) ⟶ B.toSSet)
      (hq : IsColimitDiagram (q ≫ B.ι)) : IsColimitDiagram q := by
    apply (CartesianEdgeColimits.isColimitDiagram_iff_boundaryExtension q).2
    intro n f hf
    obtain ⟨X, g, hX, hXB, hg⟩ := factor
      (IsKappaSmall.join hκ (hK i) (hasCardinalLT_of_finite _ _ hκ)) f
    obtain ⟨t, ht, htX⟩ := (hstep X hX).2.2.2 i n g (by
      erw [hg, ← Category.assoc, hf]
      exact hq)
    refine ⟨Subcomplex.lift t (htX.trans hXB), (cancel_mono B.ι).1 ?_⟩
    rw [Category.assoc, Subcomplex.lift_ι]
    exact ht.trans hg
  have cones (i : I) (d : K i ⟶ B.toSSet) :
      ∃ q : simplicialRightCone (K i) ⟶ B.toSSet,
        simplicialRightConeDiagram.app (K i) ≫ q = d ∧ IsColimitDiagram (q ≫ B.ι) := by
    obtain ⟨X, g, hX, hXB, hg⟩ := factor (hK i) d
    obtain ⟨t, ⟨ht, hc⟩, htX⟩ := (hstep X hX).2.2.1 i g
    refine ⟨Subcomplex.lift t (htX.trans hXB), (cancel_mono B.ι).1 ?_, ?_⟩
    · rw [Category.assoc, Subcomplex.lift_ι, ht, hg]
    · exact (congrArg (fun v : simplicialRightCone (K i) ⟶ C ↦ IsColimitDiagram v)
        (Subcomplex.lift_ι t (htX.trans hXB))).mpr hc
  refine ⟨B, hAB, hs, hB, ?_, fun i q ↦ ⟨?_, reflect i q⟩⟩
  · rintro _ ⟨i, rfl⟩ d
    obtain ⟨q, hq, hc⟩ := cones i d
    exact ⟨q, hq, reflect i q hc⟩
  · intro hq
    obtain ⟨r, hr, hc⟩ := cones i (simplicialRightConeDiagram.app (K i) ≫ q)
    exact isColimitDiagram_comp_of_base_eq B.ι hr.symm hq (reflect i r hc) hc

/-- The inclusion poset used on HA p. 732. We keep reflection of colimits
explicit so that comparison between two stages uses only their inclusions. -/
abbrev Stage (C : SSet.{u}) {I : Type u} (K : I → SSet.{u}) (τ : Cardinal.{u}) :=
  {B : C.Subcomplex // IsKappaSmall B.toSSet τ ∧ B.toSSet.Quasicategory ∧
    AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) B.toSSet ∧
    ∀ i (q : simplicialRightCone (K i) ⟶ B.toSSet),
      IsColimitDiagram q ↔ IsColimitDiagram (q ≫ B.ι)}

/-- All transition maps preserve the specified colimits. -/
theorem preserves_transition {C : SSet.{u}} {I : Type u} {K : I → SSet.{u}}
    {τ : Cardinal.{u}} {A B : Stage C K τ} (h : A ≤ B) :
    PreservesColimitsIndexedBy (fun L ↦ ∃ i, L = K i)
      (Subcomplex.homOfLE (show A.val ≤ B.val from h)) := by
  rintro _ ⟨i, rfl⟩ q hq
  apply (B.property.2.2.2 i _).2
  exact (A.property.2.2.2 i q).1 hq

set_option maxHeartbeats 600000 in
/-- A single regular cardinal works for every ambient category. The ordinary
union computes its simplicial colimit, and preservation can be tested on the
stages, even for functors whose target is not a quasicategory. -/
theorem exists_filtered_exhaustion {I : Type u} (K : I → SSet.{u}) :
    ∃ τ : Cardinal.{u}, ∃ _ : Fact τ.IsRegular, ∀ (C : SSet.{u}) [C.Quasicategory],
      AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) C →
      IsCardinalFiltered (Stage C K τ) τ ∧
      Nonempty (IsColimit (subcomplexUnionCocone
        (show Monotone (fun B : Stage C K τ ↦ B.val) from fun _ _ h ↦ h))) ∧
      ∀ {D : SSet.{u}} (F : C ⟶ D), PreservesColimitsIndexedBy (fun L ↦ ∃ i, L = K i) F ↔
        ∀ B : Stage C K τ, PreservesColimitsIndexedBy (fun L ↦ ∃ i, L = K i) (B.val.ι ≫ F) := by
  let T := I ⊕ Σ i, (K i).N
  let μ := max Cardinal.aleph0 (Cardinal.mk T)
  let κ := Order.succ μ
  have hκ : κ.IsRegular := Cardinal.isRegular_succ (le_max_left _ _)
  have hT : HasCardinalLT T κ :=
    (hasCardinalLT_iff_cardinal_mk_lt _ _).2 (Order.lt_succ_iff.2 (le_max_right _ _))
  have hI : HasCardinalLT I κ := hT.of_injective Sum.inl Sum.inl_injective
  have hK (i : I) : IsKappaSmall (K i) κ :=
    hT.of_injective (fun x ↦ Sum.inr ⟨i, x⟩) (by
      intro x y h
      exact eq_of_heq (Sigma.mk.inj (Sum.inr.inj h)).2)
  obtain ⟨τ, hτ, hlt, hsharp, -⟩ :=
    FunctorAccessibility.exists_sharpCardinalForShape (Δ[0] : SSet.{u}) hκ
  let : Fact κ.IsRegular := ⟨hκ⟩
  let : Fact τ.IsRegular := ⟨hτ⟩
  refine ⟨τ, inferInstance, ?_⟩
  intro C _ hC
  have extend (A : C.Subcomplex) (hA : IsKappaSmall A.toSSet τ) :
      ∃ B : Stage C K τ, A ≤ B.val := by
    obtain ⟨B, h, hp⟩ := exists_closed_subcomplex K hC hlt hsharp hI hK A hA
    exact ⟨⟨B, hp⟩, h⟩
  have hf : IsCardinalFiltered (Stage C K τ) τ := by
    constructor
    intro J _ F hF
    let A := fun j ↦ (F.obj j).val
    obtain ⟨B, hB⟩ := extend _ (IsKappaSmall.iSup A
      (hasCardinalLT_of_hasCardinalLT_arrow hF) fun j ↦ (F.obj j).property.1)
    exact ⟨{ pt := B
             ι.app j := homOfLE (show F.obj j ≤ B from (le_iSup A j).trans hB) }⟩
  let : CategoryTheory.IsFiltered (Stage C K τ) := isFiltered_of_isCardinalFiltered _ τ
  refine ⟨hf, ⟨isColimit_subcomplexUnionCocone _ ?_⟩, ?_⟩
  · rw [eq_top_iff, ← SSet.N.iSup_subcomplex_eq_top C]
    refine iSup_le fun s ↦ ?_
    have hs : IsKappaSmall s.subcomplex.toSSet τ := by
      change IsKappaSmall (Subcomplex.ofSimplex s.simplex).toSSet τ
      exact hasCardinalLT_of_finite _ _ hτ.aleph0_le
    obtain ⟨B, hB⟩ := extend _ hs
    exact hB.trans (le_iSup (fun B : Stage C K τ ↦ B.val) B)
  intro D F
  constructor
  · rintro h B _ ⟨i, rfl⟩ q hq
    exact h ⟨i, rfl⟩ (q ≫ B.val.ι) ((B.property.2.2.2 i q).1 hq)
  · rintro h _ ⟨i, rfl⟩ q hq
    have hs : IsKappaSmall (simplicialRightCone (K i)) κ :=
      IsKappaSmall.join hκ.aleph0_le (hK i)
        (hasCardinalLT_of_finite (Δ[0] : SSet.{u}).N _ hκ.aleph0_le)
    obtain ⟨B, hB⟩ := extend (Subcomplex.range q)
      (LeanFormalizations.Quasicategories.hasCardinalLT_nonDegenerate_of_epi
        (Subcomplex.toRange q) (hs.of_le hlt.le))
    let r := Subcomplex.lift q hB
    have hr : r ≫ B.val.ι = q := Subcomplex.lift_ι _ _
    have hc := h B ⟨i, rfl⟩ r ((B.property.2.2.2 i r).2
      ((congrArg (fun v : simplicialRightCone (K i) ⟶ C ↦ IsColimitDiagram v) hr).mpr hq))
    exact (congrArg (fun v : simplicialRightCone (K i) ⟶ C ↦ IsColimitDiagram (v ≫ F)) hr).mp hc

/-- Restrict an ambient mapping simplex along a stage inclusion. -/
noncomputable abbrev restrictHom {I : Type u} {K : I → SSet.{u}} {τ : Cardinal.{u}}
    (C D : SmallQuasicategory.{u}) (B : Stage C.1 K τ) :
    (C ⟶[SSet.{u + 1}] D) ⟶
      ((⟨B.val.toSSet, B.property.2.1⟩ : SmallQuasicategory.{u}) ⟶[SSet.{u + 1}] D) :=
  let A : SmallQuasicategory.{u} := ⟨B.val.toSSet, B.property.2.1⟩
  eHomWhiskerRight SSet.{u + 1}
    (ForgetEnrichment.homOf SSet.{u + 1} (catInfinity.homPointEquiv A C B.val.ι))
    (ForgetEnrichment.of SSet.{u + 1} D)

private theorem restrictHom_vertex {I : Type u} {K : I → SSet.{u}} {τ : Cardinal.{u}}
    (C D : SmallQuasicategory.{u}) (B : Stage C.1 K τ)
    (v : (C ⟶[SSet.{u + 1}] D) _⦋0⦌) :
    catInfinity.homVertexEquiv ⟨B.val.toSSet, B.property.2.1⟩ D
      ((restrictHom C D B).app (op ⦋0⦌) v) =
        B.val.ι ≫ catInfinity.homVertexEquiv C D v := by
  let A : SmallQuasicategory.{u} := ⟨B.val.toSSet, B.property.2.1⟩
  apply (catInfinity.homVertexEquiv A D).symm.injective
  rw [Equiv.symm_apply_apply, ← catInfinity.homVertexEquiv_symm_comp, Equiv.symm_apply_apply]
  rfl

private theorem range_hom_iff {T : SSet.{u + 1}} (𝒦 : ObjectProperty SSet.{u})
    (C D : SmallQuasicategory.{u}) (f : T ⟶ (C ⟶[SSet.{u + 1}] D)) :
    Subcomplex.range f ≤ colimitPreservingHom 𝒦 C D ↔
      ∀ x : T _⦋0⦌, PreservesColimitsIndexedBy 𝒦
        (catInfinity.homVertexEquiv C D (f.app (op ⦋0⦌) x)) :=
  ⟨fun h x ↦ (mem_colimitPreservingHom_zero 𝒦 C D _).1 (h _ ⟨x, rfl⟩),
    fun h ↦ range_le_fullSubcategory_of_vertices _ f h⟩

/-- The restriction test holds for entire families in the enriched Hom.
Thus the restricted mapping subcomplex is cut out by the stage restrictions. -/
theorem exists_enriched_exhaustion {I : Type u} (K : I → SSet.{u}) :
    ∃ τ : Cardinal.{u}, ∃ _ : Fact τ.IsRegular, ∀ (C : SmallQuasicategory.{u}),
      AdmitsColimitsIndexedBy (fun L ↦ ∃ i, L = K i) C.1 →
      IsCardinalFiltered (Stage C.1 K τ) τ ∧
      Nonempty (IsColimit (subcomplexUnionCocone
        (show Monotone (fun B : Stage C.1 K τ ↦ B.val) from fun _ _ h ↦ h))) ∧
      ∀ (D : SmallQuasicategory.{u}) {T : SSet.{u + 1}} (f : T ⟶ (C ⟶[SSet.{u + 1}] D)),
        Subcomplex.range f ≤ colimitPreservingHom (fun L ↦ ∃ i, L = K i) C D ↔
        ∀ B : Stage C.1 K τ, Subcomplex.range (f ≫ restrictHom C D B) ≤
          colimitPreservingHom (fun L ↦ ∃ i, L = K i) ⟨B.val.toSSet, B.property.2.1⟩ D := by
  obtain ⟨τ, hτ, h⟩ := exists_filtered_exhaustion K
  refine ⟨τ, hτ, fun C hC ↦ ?_⟩
  let : C.1.Quasicategory := C.2
  obtain ⟨hf, hc, ht⟩ := h C.1 hC
  refine ⟨hf, hc, fun D T f ↦ ?_⟩
  have compare (B : Stage C.1 K τ) (x : T _⦋0⦌) :=
    congrArg (fun v : B.val.toSSet ⟶ D.1 ↦ PreservesColimitsIndexedBy (fun L ↦ ∃ i, L = K i) v)
      (restrictHom_vertex C D B (f.app (op ⦋0⦌) x))
  simp only [range_hom_iff]
  exact ⟨fun h B x ↦ (compare B x).mpr ((ht _).1 (h x) B),
    fun h x ↦ (ht _).2 fun B ↦ (compare B x).mp (h B x)⟩

/-- The ambient part of the exhaustion in HA 4.8.4.2. The strict filtered
colimit theorem identifies the apex and each stage of the cone in Cat∞.
The mapping test uses the actual inclusions of those stages. -/
theorem exists_ambient_colimit {I : Type u} (K : I → SSet.{u}) :
    ∃ τ : Cardinal.{u}, τ.IsRegular ∧
    ∀ C : ColimitQuasicategory (fun L ↦ ∃ i, L = K i),
      let J := (SSet.uliftFunctor.{u + 1, u}).obj (nerve (Stage C.1.1 K τ))
      FunctorToTypes.Small.{u} J ∧ IsKappaFiltered J τ ∧
      (∃ q : simplicialRightCone J ⟶ catInfinity.{u}, IsColimitDiagram q ∧
        simplicialRightConePoint.app J ≫ q = SSet.const (catInfinity.vertexEquiv.symm C.1) ∧
        ∀ B : Stage C.1.1 K τ, catInfinity.vertexEquiv
          ((simplicialRightConeDiagram.app J ≫ q).app (op ⦋0⦌) (ULift.up (nerveEquiv.symm B))) =
            ⟨B.val.toSSet, B.property.2.1⟩) ∧
      ∀ (D : SmallQuasicategory.{u}) {T : SSet.{u + 1}} (f : T ⟶ (C.1 ⟶[SSet.{u + 1}] D)),
        Subcomplex.range f ≤ colimitPreservingHom (fun L ↦ ∃ i, L = K i) C.1 D ↔
        ∀ B : Stage C.1.1 K τ, Subcomplex.range (f ≫ restrictHom C.1 D B) ≤
          colimitPreservingHom (fun L ↦ ∃ i, L = K i) ⟨B.val.toSSet, B.property.2.1⟩ D := by
  obtain ⟨τ, hτ, h⟩ := exists_enriched_exhaustion K
  refine ⟨τ, hτ.out, fun C ↦ ?_⟩
  obtain ⟨hf, ⟨hc⟩, ht⟩ := h C.1 C.2
  let : CategoryTheory.IsFiltered (Stage C.1.1 K τ) := isFiltered_of_isCardinalFiltered _ τ
  refine ⟨fun _ ↦ inferInstanceAs (Small.{u} (ULift.{u + 1} _)), ?_, ?_, ht⟩
  · rw [isKappaFiltered_iff_shared, LeanFormalizations.Quasicategories.isKappaFiltered_ulift_iff,
      ← isKappaFiltered_iff_shared, isKappaFiltered_nerve_iff hτ.out]
    intro S hS
    refine ⟨IsCardinalFiltered.max Subtype.val hS, fun B hB ↦ ?_⟩
    exact leOfHom (IsCardinalFiltered.toMax Subtype.val hS ⟨B, hB⟩)
  · obtain ⟨_, q, hq, ha, hb⟩ := CompactEssentiallySmall.exists_strictColimitCone_catInfinity
      (subcomplexUnionDiagram (show Monotone (fun B : Stage C.1.1 K τ ↦ B.val) from
        fun _ _ h ↦ h)) (fun B ↦ B.property.2.1) hc
    exact ⟨q, hq, ha, hb⟩

private noncomputable abbrev arrow {𝒦 : ObjectProperty SSet.{u}}
    (A B : catInfinityColimitSimplicial 𝒦) (f : A.1.1 ⟶ B.1.1)
    (hf : PreservesColimitsIndexedBy 𝒦 f) :
    ForgetEnrichment.of SSet.{u + 1} A ⟶ ForgetEnrichment.of SSet.{u + 1} B :=
  ForgetEnrichment.homOf SSet.{u + 1}
    (colimitPreservingPoint (C := A.1) (D := B.1) f hf :
      𝟙_ SSet.{u + 1} ⟶ (A ⟶[SSet.{u + 1}] B))

private theorem arrow_inverse {𝒦 : ObjectProperty SSet.{u}}
    (A B : catInfinityColimitSimplicial 𝒦) (f : A.1.1 ⟶ B.1.1) (g : B.1.1 ⟶ A.1.1)
    (hf : PreservesColimitsIndexedBy 𝒦 f) (hg : PreservesColimitsIndexedBy 𝒦 g)
    (h : f ≫ g = 𝟙 _) : arrow A B f hf ≫ arrow B A g hg = 𝟙 _ := by
  unfold arrow
  erw [← ForgetEnrichment.homOf_comp, ← ForgetEnrichment.homOf_eId]
  apply congrArg (fun p : 𝟙_ SSet.{u + 1} ⟶ (A ⟶[SSet.{u + 1}] A) ↦
    ForgetEnrichment.homOf SSet.{u + 1} (X := A) (Y := A) p)
  apply (cancel_mono (colimitPreservingHom 𝒦 A.1 A.1).ι).1
  erw [Category.assoc (λ_ (𝟙_ SSet.{u + 1})).inv, Category.assoc (_ ⊗ₘ _)]
  erw [eComp_colimitQuasicategory_ι 𝒦 A B A,
    tensorHom_comp_tensorHom_assoc, colimitPreservingPoint_ι, colimitPreservingPoint_ι,
    ← catInfinity.homPointEquiv_comp, h, catInfinity.homPointEquiv_id, eId_colimitQuasicategory_ι]

private noncomputable abbrev vertex {𝒦 : ObjectProperty SSet.{u}}
    (A : catInfinityColimitSimplicial 𝒦) : (catInfinityColimit 𝒦) _⦋0⦌ :=
  simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 1} A)

private theorem vertex_iso {𝒦 : ObjectProperty SSet.{u}}
    (A B : catInfinityColimitSimplicial 𝒦) (e : A.1.1 ≅ B.1.1) :
    Nonempty (HomotopyCategory.mk (vertex A) ≅ HomotopyCategory.mk (vertex B)) := by
  let : A.1.1.Quasicategory := A.1.2
  let : B.1.1.Quasicategory := B.1.2
  have hf := PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
    (SSet.categoricalEquivalences.of_isIso e.hom)
  have hg := PreservesColimitsIndexedBy.of_categoricalEquivalences 𝒦
    (SSet.categoricalEquivalences.of_isIso e.inv)
  refine ⟨⟨HomotopyCategory.homMk (simplicialNerveEdge (arrow A B e.hom hf)),
    HomotopyCategory.homMk (simplicialNerveEdge (arrow B A e.inv hg)), ?_, ?_⟩⟩
  · erw [homMk_simplicialNerveEdge_comp, arrow_inverse A B _ _ hf hg e.hom_inv_id,
      simplicialNerveEdge_id]
    exact HomotopyCategory.homMk_id _
  · erw [homMk_simplicialNerveEdge_comp, arrow_inverse B A _ _ hg hf e.inv_hom_id,
      simplicialNerveEdge_id]
    exact HomotopyCategory.homMk_id _

/-- The full subcategory on the τ-small objects used in HA 4.8.4.2. -/
@[expose] noncomputable def boundedObjects (𝒦 : ObjectProperty SSet.{u}) (τ : Cardinal.{u}) :
    (catInfinityColimit 𝒦).Subcomplex :=
  fullSubcategory (catInfinityColimit 𝒦) fun x ↦
    ∃ A : catInfinityColimitSimplicial 𝒦, IsKappaSmall A.1.1 τ ∧
      x = HomotopyCategory.mk (simplicialNerveVertex (ForgetEnrichment.of SSet.{u + 1} A))

/-- The bounded objects form an essentially small full subcategory. A code
for the underlying simplicial set determines at most one isomorphism class
in the restricted nerve, since both directions of an isomorphism preserve
the specified colimits. -/
theorem essentiallySmall_boundedObjects (𝒦 : ObjectProperty SSet.{u}) {τ : Cardinal.{u}}
    (hτ : τ.IsRegular) :
    IsEssentiallySmallQuasicategory.{u} (boundedObjects 𝒦 τ).toSSet := by
  let : (catInfinityColimit 𝒦).Quasicategory := quasicategory_catInfinityColimit 𝒦
  unfold boundedObjects
  refine essentiallySmall_of_small_objectClasses
    (fun x y _ _ ↦ catInfinityColimit_isLocallySmall 𝒦 x y) ?_
  let codes := {s : SmallSSetData τ // ∃ A : catInfinityColimitSimplicial 𝒦,
    Nonempty (s.toSSet ≅ A.1.1)}
  let rep (s : codes) := s.property.choose
  let cls (s : codes) := Quotient.mk (isIsomorphicSetoid (catInfinityColimit 𝒦).HomotopyCategory)
    (HomotopyCategory.mk (vertex (rep s)))
  refine small_subset (s := Set.range cls) ?_
  rintro _ ⟨_, ⟨A, hA, rfl⟩, rfl⟩
  obtain ⟨s, e, -⟩ := LiteralColimitPreservingPresentability.exists_smallSSetData_iso
    (J := A.1.1) hτ hA
  let i : codes := ⟨s, A, ⟨e⟩⟩
  obtain ⟨f⟩ := i.property.choose_spec
  exact ⟨i, Quotient.sound (vertex_iso (rep i) A (f.symm ≪≫ e))⟩

/-- It suffices to establish compactness and generation in the restricted
nerve. The essentially small full subcategory can be replaced by an actual
small model without changing the resulting colimit objects. -/
theorem presentable_of_bounded_generation (𝒦 : ObjectProperty SSet.{u}) {τ : Cardinal.{u}}
    (hτ : τ.IsRegular)
    (hcol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (catInfinityColimit 𝒦))
    (hcompact : ∀ x : (boundedObjects 𝒦 τ).toSSet _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ ((boundedObjects 𝒦 τ).ι.app _ x))
    (hgen : ∀ x : (catInfinityColimit 𝒦) _⦋0⦌,
      ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J) (_ : IsKappaFiltered J τ)
        (q : simplicialRightCone J ⟶ catInfinityColimit 𝒦),
        IsColimitDiagram q ∧ Subcomplex.range (simplicialRightConeDiagram.app J ≫ q) ≤
          boundedObjects 𝒦 τ ∧ colimitConeApex q = x) :
    IsPresentableQuasicategory.{u, u + 1} (catInfinityColimit 𝒦) := by
  let X := catInfinityColimit 𝒦
  let P := boundedObjects 𝒦 τ
  let : X.Quasicategory := quasicategory_catInfinityColimit 𝒦
  let : P.toSSet.Quasicategory := fullSubcategory_quasicategory _
  obtain ⟨M, hs, hM, g, hg⟩ := essentiallySmall_boundedObjects 𝒦 hτ
  let : M.Quasicategory := hM
  obtain ⟨r, -, hr⟩ := (categoricalEquivalences_iff_exists_inverse g).1 hg
  have hir : AreHomotopic (r ≫ g) (𝟙 P.toSSet) :=
    (areHomotopic_iff_functionSpaceIsoClass_eq _ _).2 hr
  have hf : HasSmallKappaFilteredColimits.{u + 1, u, u} X τ :=
    ⟨inferInstance, hτ, fun {_} _ _ d ↦ hcol d⟩
  refine ⟨⟨catInfinityColimit_isLocallySmall 𝒦, τ, hf, M, hM, hs, g ≫ P.ι,
    AccessibleLocalization.isFullyFaithful_comp
      (AccessibleLocalization.isFullyFaithful_of_categoricalEquivalences hg)
      (isFullyFaithful_fullSubcategory_ι _), fun m ↦ hcompact (g.app _ m), ?_⟩, hcol⟩
  intro x
  obtain ⟨J, hJ, hfilter, q, hq, hle, rfl⟩ := hgen x
  let d := Subcomplex.lift (simplicialRightConeDiagram.app J ≫ q) hle
  have hd : d ≫ P.ι = simplicialRightConeDiagram.app J ≫ q := Subcomplex.lift_ι _ _
  obtain ⟨c, hc, hc'⟩ := hf.exists_colimit hfilter ((d ≫ r) ≫ g ≫ P.ι)
  refine ⟨J, hJ, hfilter, d ≫ r, c, hc, hc', ?_⟩
  apply IsColimitDiagram.nonempty_apex_iso hc' hq
  rw [hc, Category.assoc, ← hd]
  have h := hir.comp_left d
  erw [Category.comp_id] at h
  simpa only [Category.assoc] using h.comp_right P.ι

private theorem underlying_vertex (𝒦 : ObjectProperty SSet.{u}) (x : (catInfinityColimit 𝒦) _⦋0⦌) :
    catInfinity.vertexEquiv ((catInfinityColimitToCatInfinity 𝒦).app _ x) =
      (coherentNerveVertexEquiv (catInfinityColimitSimplicial 𝒦) x).1 :=
  coherentNerveVertexEquiv_naturality (catInfinityColimitSimplicialToCatInfinity 𝒦) x

private theorem bounded_of_underlying {𝒦 : ObjectProperty SSet.{u}} {τ : Cardinal.{u}}
    (x : (catInfinityColimit 𝒦) _⦋0⦌)
    (hx : IsKappaSmall (catInfinity.vertexEquiv
      ((catInfinityColimitToCatInfinity 𝒦).app _ x)).1 τ) :
    x ∈ (boundedObjects 𝒦 τ).obj (op ⦋0⦌) := by
  rw [underlying_vertex] at hx
  let D := catInfinityColimitSimplicial 𝒦
  rw [boundedObjects, mem_fullSubcategory_obj_zero]
  refine ⟨coherentNerveVertexEquiv D x, hx, congrArg HomotopyCategory.mk ?_⟩
  apply (simplicialNerveVertexEquiv (ForgetEnrichment SSet.{u + 1} D)).injective
  rw [simplicialNerveVertex, Equiv.apply_symm_apply]
  exact congrArg (ForgetEnrichment.of SSet.{u + 1}) (coherentNerveVertexEquiv_eval x).symm

/-- A lifted colimit cone can be checked on its ambient apex and ambient
stage objects. No separate factorization through the small model is needed. -/
theorem presentable_of_lifted_colimits (𝒦 : ObjectProperty SSet.{u}) {τ : Cardinal.{u}}
    (hτ : τ.IsRegular)
    (hcol : PresheafAmbient.AdmitsSmallColimits.{u, u + 1} (catInfinityColimit 𝒦))
    (hcompact : ∀ x : (boundedObjects 𝒦 τ).toSSet _⦋0⦌,
      IsKappaCompactObject.{u + 1, u, u} τ ((boundedObjects 𝒦 τ).ι.app _ x))
    (hlift : ∀ C : ColimitQuasicategory 𝒦,
      ∃ (J : SSet.{u + 1}) (_ : FunctorToTypes.Small.{u} J) (_ : IsKappaFiltered J τ)
        (r : simplicialRightCone J ⟶ catInfinityColimit 𝒦),
        IsColimitDiagram r ∧
        simplicialRightConePoint.app J ≫ r ≫ catInfinityColimitToCatInfinity 𝒦 =
          SSet.const (catInfinity.vertexEquiv.symm C.1) ∧
        ∀ k : J _⦋0⦌, IsKappaSmall (catInfinity.vertexEquiv
          ((simplicialRightConeDiagram.app J ≫ r ≫ catInfinityColimitToCatInfinity 𝒦).app _ k)).1 τ) :
    IsPresentableQuasicategory.{u, u + 1} (catInfinityColimit 𝒦) := by
  apply presentable_of_bounded_generation 𝒦 hτ hcol hcompact
  intro x
  let D := catInfinityColimitSimplicial 𝒦
  let C := coherentNerveVertexEquiv D x
  obtain ⟨J, hs, hf, r, hr, ha, hb⟩ := hlift C
  refine ⟨J, hs, hf, r, hr, ?_, ?_⟩
  · apply range_le_fullSubcategory_of_vertices
    intro k
    exact (mem_fullSubcategory_obj_zero _ _).1
      (bounded_of_underlying ((simplicialRightConeDiagram.app J ≫ r).app _ k) (hb k))
  · apply (coherentNerveVertexEquiv D).injective
    apply Subtype.ext
    change (coherentNerveVertexEquiv D (colimitConeApex r)).1 = C.1
    refine (underlying_vertex 𝒦 (colimitConeApex r)).symm.trans ?_
    have h := congrArg SSet.yonedaEquiv ha
    rw [← Category.assoc, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const] at h
    exact (congrArg catInfinity.vertexEquiv h).trans (Equiv.apply_symm_apply _ _)

end ColimitExhaustion

end HABook
