module

public import HASpec.Ch01.S03.S04.I025
-- Reuse the ordinary diagram-model evaluation facts used by the pinned HTT proof.
import all HigherToposTheory.Chapter1.DiagramModelPostcomposition
import all HigherToposTheory.Chapter1.ProperDiagramModelCategories

open CategoryTheory Limits HomotopicalAlgebra HigherToposTheory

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

end HABook
