module

public import HASpec.Ch04.S08.S04.I002
public import HigherAlgebra.Operad.InfinityOperad
import HigherAlgebra.ColoredOperad.Simplicial.InfinityOperad
import HigherAlgebra.MarkedSimplicialSet.AbsoluteEquivalences
import HigherAlgebra.Operad.Examples
import HigherAlgebra.Operad.Product
import HigherAlgebra.Operad.SymmetricMonoidalSubcategory
import HigherAlgebra.SimplicialSet.FullSubcomplexHomotopy
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices
import HigherToposTheory.Chapter3.MarkedSharpEnrichment
import HigherToposTheory.Chapter5.FreeCocompletionUniqueness

/-!
# HA Lemma 4.8.4.2

The mapping complexes of the coherent nerve have small models, using the
cores of the categories of colimit-preserving functors. Evaluation from such
a functor category preserves the specified colimits in both variables. The
reviewed projection is an ∞-operad, and a coCartesian fibration structure
on that projection supplies the binary tensor functor.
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

private theorem naturalOverPoint_eq_equivalenceMarking (C : SSet.{u}) [C.Quasicategory] :
    (MarkedSSet.naturalOverPoint C).left = equivalenceMarking C := by
  let : (MarkedSSet.naturalOverPoint C).left.obj.Quasicategory := ‹C.Quasicategory›
  apply eq_equivalenceMarking
  intro e
  let p := stdSimplex.isTerminalObj₀.from C
  let a := Edge.mk' (SSet.yonedaEquiv e)
  have h := (isCartesianEdge_iff_isIso_homMk_of_isTerminal p stdSimplex.isTerminalObj₀ a).trans
    (isIso_homMk_iff_nonempty_invStruct a)
  change HigherToposTheory.IsCartesianEdge p e ↔ Nonempty a.InvStruct
  have he : SSet.yonedaEquiv.symm a.edge = e := SSet.yonedaEquiv.symm_apply_apply e
  exact (iff_of_eq (congrArg (HigherToposTheory.IsCartesianEdge p) he.symm)).trans h

set_option maxHeartbeats 1000000 in
private theorem kanComplex_colimitMulSubcomplex (𝒦 : ObjectProperty SSet.{u})
    (I : Type (u + 1)) (X : I → ColimitQuasicategory 𝒦) (Y : ColimitQuasicategory 𝒦) :
    (colimitMulSubcomplex 𝒦 I X Y : SSet.{u + 1}).KanComplex := by
  let A := prodMarked I (fun i ↦ cqVal (X i))
  let B := smallQuasicategoryMarkedValue (cqVal Y)
  let : B.obj.Quasicategory := (quasicategory_ulift_iff Y.1.1).2 Y.1.2
  have hB : B = equivalenceMarking B.obj :=
    naturalOverPoint_eq_equivalenceMarking B.obj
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

end HABook
