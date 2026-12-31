module
public import HASpec.Ch03.S01.S03.I002

import HigherToposTheory.Chapter2.CartesianFiberSequences
import LeanFormalizations.Quasicategories.KanHomotopyCategory

open CategoryTheory HomotopicalAlgebra HigherToposTheory
open LeanFormalizations.Quasicategories
open scoped SSet.modelCategoryQuillen

universe u

namespace HABook
open KanHomotopyCategory

/-- The last triangle in HA 3.1.3.2. The bottom map is fixed before choosing the
two restrictions from the correspondence. -/
private theorem freeAlgebraComparison_of_triangle {X Y Z : SSet.{u}}
    [X.KanComplex] [Y.KanComplex] (γ : X ⟶ Y) (β : Z ⟶ X) (β' : Z ⟶ Y)
    (hβ : trivialKanFibrations β) (hβ' : trivialKanFibrations β')
    (comm : Nonempty (SSet.Homotopy (β ≫ γ) β')) :
    HasSimplicialHomotopyInverse γ := by
  have : Fibration β := fibration_of_trivialKanFibrations hβ
  have : Z.KanComplex := isFibrant_of_fibration β
  let A : KanHomotopyCategory := ⟨X, inferInstance⟩
  let B : KanHomotopyCategory := ⟨Y, inferInstance⟩
  let D : KanHomotopyCategory := ⟨Z, inferInstance⟩
  have : IsIso (classOf (X := D) (Y := A) β) := by
    apply (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hβ
  have : IsIso (classOf (X := D) (Y := A) β ≫ classOf (X := A) (Y := B) γ) := by
    rw [← classOf_comp, (classOf_eq_iff_homotopy (X := D) (Y := B) _ _).2 comm]
    apply (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact hβ'
  exact (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := A) (Y := B) γ).1
    (IsIso.of_isIso_comp_left (classOf (X := D) (Y := A) β) _)

end HABook
