module

public import HASpec.Ch04.S08.S04.I002
import HigherToposTheory.Chapter2.CoherentNerveMappingVertices

/-!
# HA Lemma 4.8.4.2: local smallness

The mapping complexes of the coherent nerve have small models, using the
cores of the categories of colimit-preserving functors.
-/

public section

open CategoryTheory EnrichedCategory HigherToposTheory Opposite SSet
open CocompletionInclusionAdjoint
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

end HABook
