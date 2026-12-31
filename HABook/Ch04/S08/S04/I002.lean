module

public import HASpec.Ch04.S08.S04.I002
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

/-!
# HA Lemma 4.8.4.2

The mapping complexes of the coherent nerve have small models, using the
cores of the categories of colimit-preserving functors. Evaluation from such
a functor category preserves the specified colimits in both variables.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory MonoidalCategory MonoidalClosed Opposite SSet
open CocompletionInclusionAdjoint ColimitPreservingBifunctors
open scoped Simplicial

universe u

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

end HABook
