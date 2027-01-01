module

public import HASpec.Ch02.S02.S06.I011
import HigherAlgebra.Operad.CocartesianFibrationCriterion
import HigherToposTheory.Chapter4.LeftKanFactorizationCocartesian
import HigherToposTheory.Chapter5.LocallyCocartesianCriterion
import HigherToposTheory.Chapter5.ProductColimits
import HigherToposTheory.Chapter6.GeometricMorphismDuality
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SSet
open CartesianMonoidalCategory (fst lift snd)
open LeanFormalizations.Quasicategories (cylinderMappingFiber cylinderMappingFiberHomEquiv
  leftCylinderEndpoint)
open scoped Simplicial

universe u

namespace HABook

private theorem curry_fst_eq_const_vertex {P Q A : SSet.{u}} (f : P ⟶ Q) :
    curry (fst P A ≫ f) = SSet.const (functionSpaceVertexEquiv P Q f) := by
  let i := CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso
    (C := SSet.{u}) stdSimplex.isTerminalObj₀
  have hv : (SSet.const (functionSpaceVertexEquiv P Q f) : (Δ[0] : SSet.{u}) ⟶ _) =
      i.inv ≫ curry' f := by
    rw [← SSet.yonedaEquiv_symm_zero (functionSpaceVertexEquiv P Q f), functionSpaceVertexEquiv,
      Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply, Iso.homCongr_apply,
      curryHomEquiv'_apply, Iso.refl_hom, Category.comp_id]
  rw [← SSet.comp_const (stdSimplex.isTerminalObj₀.from A) (functionSpaceVertexEquiv P Q f), hv]
  rw [← Category.assoc]
  unfold curry'
  rw [← curry_natural_left]
  congr 1

/-- Curry the evaluation on the two fixed endpoints to obtain the comparison map. -/
private theorem exists_dayConvolutionCylinderMap {P Q F : SSet.{u}} (G : P ⊗ ((Δ[1] : SSet.{u}) ⊗ F) ⟶ Q)
    (f g : P ⟶ Q)
    (h₀ : (P ◁ leftCylinderEndpoint 0 F) ≫ G = fst P F ≫ f)
    (h₁ : (P ◁ leftCylinderEndpoint 1 F) ≫ G = fst P F ≫ g) :
    ∃ ψ : F ⟶ cylinderMappingFiber (functionSpaceVertexEquiv P Q f) (functionSpaceVertexEquiv P Q g),
      (cylinderMappingFiberHomEquiv _ _ ψ).val = curry G := by
  let E := cylinderMappingFiberHomEquiv (T := F)
    (functionSpaceVertexEquiv P Q f) (functionSpaceVertexEquiv P Q g)
  let H : { h : (Δ[1] : SSet.{u}) ⊗ F ⟶ (ihom P).obj Q //
    leftCylinderEndpoint 0 F ≫ h = SSet.const (functionSpaceVertexEquiv P Q f) ∧
    leftCylinderEndpoint 1 F ≫ h = SSet.const (functionSpaceVertexEquiv P Q g) } :=
    ⟨curry G, by
      constructor
      · rw [← curry_natural_left, h₀, curry_fst_eq_const_vertex]
      · rw [← curry_natural_left, h₁, curry_fst_eq_const_vertex]⟩
  exact ⟨E.symm H, congrArg Subtype.val (E.apply_symm_apply H)⟩

/-- Restrict the paired evaluation to one endpoint before applying the norm map. -/
private theorem dayConvolutionPullbackEndpoint {P F C E O : SSet.{u}}
    {p : C ⟶ O} {qE : E ⟶ O} (i : Fin 2) (M : (Δ[1] : SSet.{u}) ⊗ P ⟶ C)
    (ev : (Δ[1] : SSet.{u}) ⊗ F ⟶ E) (w : E _⦋0⦌) (f : P ⟶ C)
    (b : P ⊗ ((Δ[1] : SSet.{u}) ⊗ F) ⟶ pullback qE p) (b₀ : P ⟶ pullback qE p)
    (hbE : b ≫ pullback.fst qE p = snd P ((Δ[1] : SSet.{u}) ⊗ F) ≫ ev)
    (hbC : b ≫ pullback.snd qE p =
      lift (snd P ((Δ[1] : SSet.{u}) ⊗ F) ≫ fst Δ[1] F)
        (fst P ((Δ[1] : SSet.{u}) ⊗ F)) ≫ M)
    (hb₀E : b₀ ≫ pullback.fst qE p = SSet.const w) (hb₀C : b₀ ≫ pullback.snd qE p = f)
    (hev : leftCylinderEndpoint i F ≫ ev = SSet.const w)
    (hM : leftCylinderEndpoint i P ≫ M = f) :
    (P ◁ leftCylinderEndpoint i F) ≫ b = fst P F ≫ b₀ := by
  have hs := CartesianMonoidalCategory.whiskerLeft_snd P (leftCylinderEndpoint i F)
  have hswap : (P ◁ leftCylinderEndpoint i F) ≫
      lift (snd P ((Δ[1] : SSet.{u}) ⊗ F) ≫ fst Δ[1] F)
        (fst P ((Δ[1] : SSet.{u}) ⊗ F)) = fst P F ≫ leftCylinderEndpoint i P := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← Category.assoc (P ◁ leftCylinderEndpoint i F), hs]
      simp [leftCylinderEndpoint, SSet.comp_const]
    · simp [leftCylinderEndpoint]
  apply pullback.hom_ext
  · rw [Category.assoc, hbE, Category.assoc, hb₀E,
      ← Category.assoc (P ◁ leftCylinderEndpoint i F), hs, Category.assoc, hev]
    simp only [SSet.comp_const]
  · rw [Category.assoc, hbC, Category.assoc, hb₀C,
      ← Category.assoc (P ◁ leftCylinderEndpoint i F), hswap, Category.assoc, hM]

open HigherToposTheory HigherAlgebra
open HigherToposTheory.PresentableFibrations (strictFiber)

-- The chosen section of the inert transports is the left vertical equivalence on p. 229.
private theorem daySourceEquivalence {C O : SSet.{u}} [C.Quasicategory] [O.Quasicategory]
    {r : O ⟶ FinitePointed.nerve.{u}} {p : C ⟶ O}
    (hr : Operad.IsInfinityOperad r) (hp : IsCocartesianFibration p)
    (hc : Operad.IsInfinityOperad (p ≫ r)) {N : FinitePointed.{u}}
    {X : O _⦋0⦌} {Xi : ULift.{u} (Fin N.arity) → O _⦋0⦌} {g : ∀ i, Edge X (Xi i)}
    (hs : Operad.IsDirectSum r Xi X g)
    {FC : ∀ i, strictFiber p X ⟶ strictFiber p (Xi i)}
    (hFC : ∀ i, ∃ H, HigherAlgebra.Quasicategory.IsEdgeTransport p (g i) (FC i) H)
    {eC : (∏ᶜ fun i ↦ strictFiber p (Xi i)) ⟶ strictFiber p X}
    (he : AreHomotopic (eC ≫ Pi.lift FC) (𝟙 _)) : categoricalEquivalences eC := by
  have : InnerFibration p := ((isCocartesianFibration_iff_exists_isCocartesianEdge p).1 hp).1
  have : (∏ᶜ fun i ↦ strictFiber p (Xi i)).Quasicategory :=
    quasicategory_pi_of_factors fun i ↦ HigherAlgebra.Quasicategory.quasicategory_strictFiber (Xi i)
  exact categoricalEquivalences.of_postcomp _ _ (hr.categoricalEquivalences_lift hp hc hs hFC)
    ((categoricalEquivalences_iff_of_areHomotopic he).2 (categoricalEquivalences.id_mem _))

-- Pasting the two pullbacks identifies each endpoint with the original strict fiber.
private theorem dayFiberComparison {C O : SSet.{u}} (p : C ⟶ O)
    (φ : (Δ[1] : SSet.{u}) ⟶ O) (i : Fin 2) :
    let Z := φ.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm i)
    ∃ k : strictFiber p Z ⟶ correspondenceFiber (pullback.fst φ p) i,
      categoricalEquivalences k ∧
      k ≫ pullback.fst _ _ ≫ pullback.snd φ p = pullback.fst p _ := by
  intro Z
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  let z : (Δ[0] : SSet.{u}) ⟶ O := SSet.const Z
  let a : pullback p z ⟶ pullback φ p :=
    pullback.lift (pullback.snd p z ≫ v) (pullback.fst p z) (by
      rw [Category.assoc, pullback.condition]
      exact congrArg (pullback.snd p z ≫ ·) (SSet.const_comp _ _))
  have h : IsPullback a (pullback.snd p z) (pullback.fst φ p) v := by
    refine IsPullback.of_right ?_ (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback φ p).flip
    rw [show a ≫ pullback.snd φ p = pullback.fst p z from pullback.lift_snd _ _ _,
      show v ≫ φ = z from SSet.const_comp _ _]
    exact IsPullback.of_hasPullback p z
  refine ⟨h.isoPullback.hom, categoricalEquivalences.of_isIso _, ?_⟩
  rw [← Category.assoc, h.isoPullback_hom_fst]
  exact pullback.lift_snd _ _ _
end HABook
