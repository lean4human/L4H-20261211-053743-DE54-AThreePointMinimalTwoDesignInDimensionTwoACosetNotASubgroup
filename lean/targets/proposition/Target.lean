import Mathlib

open Complex

/-- $e^{i\theta}$ for $\theta \in \mathbb T = \mathbb R/(2\pi\mathbb Z)$. -/
noncomputable def ePhase (θ : Real.Angle) : ℂ := (Real.Angle.toCircle θ : ℂ)

/-- Eq. (moment) of the note: a nonempty finite set `X` of phase functions is a uniformly
weighted projective toric two-design. -/
def IsDesign2 {ι : Type} [Fintype ι] [DecidableEq ι] (X : Finset (ι → Real.Angle)) : Prop :=
  X.Nonempty ∧ ∀ a₁ a₂ b₁ b₂ : ι,
    (1 / (X.card : ℂ)) * ∑ φ ∈ X, ePhase (φ a₁ + φ a₂ - φ b₁ - φ b₂) =
      if ({a₁, a₂} : Multiset ι) = {b₁, b₂} then 1 else 0

/-- `X` is (the carrier of) an additive subgroup of the torus of phase functions. -/
def IsSubgroupSet {ι : Type} (X : Finset (ι → Real.Angle)) : Prop :=
  ∃ H : AddSubgroup (ι → Real.Angle), (H : Set (ι → Real.Angle)) = ↑X

/-- `X` is a coset $H + a$ of an additive subgroup $H$. -/
def IsCosetSet {ι : Type} (X : Finset (ι → Real.Angle)) : Prop :=
  ∃ H : AddSubgroup (ι → Real.Angle), ∃ a : ι → Real.Angle,
    (fun h => h + a) '' (H : Set (ι → Real.Angle)) = ↑X

open Classical in
/-- The three points $(0,\pi/3), (0,\pi), (0,5\pi/3)$ of $P(\mathbb T^2)$. -/
noncomputable def X3 : Finset (Fin 2 → Real.Angle) :=
  {![0, ((Real.pi / 3 : ℝ) : Real.Angle)], ![0, ((Real.pi : ℝ) : Real.Angle)],
    ![0, ((5 * Real.pi / 3 : ℝ) : Real.Angle)]}

def wishpool_target_prop : Prop :=
  X3.card = 3 ∧
  IsDesign2 X3 ∧
  -- minimal size: every uniformly weighted two-design in $P(\mathbb T^2)$ has at least 3 points
  (∀ Y : Finset (Fin 2 → Real.Angle), (∀ φ ∈ Y, φ 0 = 0) → IsDesign2 Y → 3 ≤ Y.card) ∧
  IsCosetSet X3 ∧
  ¬ IsSubgroupSet X3
