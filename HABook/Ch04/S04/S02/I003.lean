module

public import HASpec.Ch04.S04.S02.I003

open CategoryTheory HigherAlgebra Limits Opposite SSet
open HigherToposTheory (IsCocartesianEdge)
open scoped Simplicial

universe u

namespace HABook

/-- On either endpoint of the Tens correspondence, every edge has constant
time coordinate. Hence the generalized map condition suffices for inertness
on the fiber, even without using cocartesianness in the source fiber. -/
private theorem relativeTensorFiberRestriction {T C : SSet.{u}}
    (t : T ⟶ Δ[1]) (v : Fin 2 → (Δ[1] : SSet.{u}) _⦋0⦌)
    (p : T ⟶ FinitePointed.nerve.{u}) (s : C ⟶ FinitePointed.nerve.{u})
    (F : T ⟶ C) (P : ((Δ[1] : SSet.{u}) ⟶ FinitePointed.nerve.{u}) → Prop)
    (hF : F ≫ s = p)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ T,
      P (e ≫ p) ∧ (∃ i, e ≫ t = SSet.const (v i)) →
        P ((e ≫ F) ≫ s) ∧ IsCocartesianEdge s (e ≫ F)) (i : Fin 2) :
    let j := pullback.fst t (SSet.const (v i) : (Δ[0] : SSet.{u}) ⟶ Δ[1])
    (j ≫ F) ≫ s = j ≫ p ∧
      ∀ e : (Δ[1] : SSet.{u}) ⟶ _, P (e ≫ j ≫ p) ∧ IsCocartesianEdge (j ≫ p) e →
        P ((e ≫ j ≫ F) ≫ s) ∧ IsCocartesianEdge s (e ≫ j ≫ F) := by
  intro j
  refine ⟨by rw [Category.assoc, hF], ?_⟩
  intro e he
  rw [← Category.assoc e j F]
  apply h
  refine ⟨by rw [Category.assoc]; exact he.1, i, ?_⟩
  unfold j
  rw [Category.assoc, pullback.condition, SSet.comp_const, SSet.comp_const]

end HABook
