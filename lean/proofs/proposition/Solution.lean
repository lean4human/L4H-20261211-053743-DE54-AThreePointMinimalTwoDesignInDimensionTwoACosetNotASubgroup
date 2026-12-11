import Target

open Complex
open scoped BigOperators

private noncomputable def α : Real.Angle := (Real.pi / 3 : ℝ)

private theorem alpha_zsmul_eq_zero (k : ℤ) : k • α = 0 ↔ 6 ∣ k := by
  unfold α
  rw [← Real.Angle.coe_zsmul, Real.Angle.coe_eq_zero_iff]
  constructor
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    simp only [zsmul_eq_mul] at hq
    have h : (k : ℝ) = 6 * (q : ℝ) := by
      apply mul_right_cancel₀ Real.pi_pos.ne'
      nlinarith only [hq]
    exact_mod_cast h
  · rintro ⟨q, rfl⟩
    refine ⟨q, ?_⟩
    simp only [zsmul_eq_mul]
    push_cast
    ring

private noncomputable def point (a : Real.Angle) : Fin 2 → Real.Angle := ![0, a]

private theorem point_injective : Function.Injective point := by
  intro a b h
  simpa [point] using congrFun h 1

private theorem point_add (a b : Real.Angle) : point (a + b) = point a + point b := by
  ext i
  fin_cases i <;> simp [point]

private theorem phase_zero : ePhase 0 = 1 := by simp [ePhase]

private theorem phase_add (a b : Real.Angle) : ePhase (a + b) = ePhase a * ePhase b := by
  simp [ePhase]

private theorem phase_ne_zero (a : Real.Angle) : ePhase a ≠ 0 := Circle.coe_ne_zero _

private theorem phase_injective : Function.Injective ePhase := by
  intro a b h
  have he : Real.Angle.toCircle a = Real.Angle.toCircle b := Subtype.ext h
  simpa using congrArg (fun z : Circle => (Complex.arg (z : ℂ) : Real.Angle)) he

private theorem phase_nsmul (n : ℕ) (a : Real.Angle) : ePhase (n • a) = ePhase a ^ n := by
  induction n with
  | zero => simp [phase_zero]
  | succ n ih => simp [succ_nsmul, phase_add, ih, pow_succ, mul_comm]

private theorem phase_sum (t : ℤ) (ht : ¬ 6 ∣ 2 * t) :
    ePhase (t • α) + ePhase (t • (3 : ℤ) • α) + ePhase (t • (5 : ℤ) • α) = 0 := by
  let z := ePhase ((2 * t) • α)
  have hz1 : z ≠ 1 := by
    intro hh
    apply ht
    apply (alpha_zsmul_eq_zero (2 * t)).mp
    apply phase_injective
    simpa [z, phase_zero] using hh
  have hz3 : z ^ 3 = 1 := by
    change ePhase ((2 * t) • α) ^ 3 = 1
    rw [← phase_nsmul]
    change ePhase ((3 : ℤ) • ((2 * t) • α)) = 1
    rw [← mul_smul, show (3 * (2 * t) : ℤ) = 6 * t by ring,
      (alpha_zsmul_eq_zero (6 * t)).mpr (dvd_mul_right 6 t), phase_zero]
  have hpoly : 1 + z + z ^ 2 = 0 := by
    have hmul : (z - 1) * (1 + z + z ^ 2) = 0 := by linear_combination hz3
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hz1)
  have hthree : t • (3 : ℤ) • α = t • α + (2 * t) • α := by
    rw [← mul_smul, ← add_zsmul]
    congr 1
    ring
  have hfive : t • (5 : ℤ) • α = t • α + (2 : ℕ) • ((2 * t) • α) := by
    rw [← mul_smul]
    change (t * 5) • α = t • α + (2 : ℤ) • ((2 * t) • α)
    rw [← mul_smul, ← add_zsmul]
    congr 1
    ring
  rw [hthree, hfive, phase_add, phase_add, phase_nsmul]
  change ePhase (t • α) + ePhase (t • α) * z + ePhase (t • α) * z ^ 2 = 0
  linear_combination ePhase (t • α) * hpoly

open Classical in
private theorem points_eq :
    X3 = {point α, point ((3 : ℤ) • α), point ((5 : ℤ) • α)} := by
  have h3 : (3 : ℤ) • α = (Real.pi : Real.Angle) := by
    rw [α, ← Real.Angle.coe_zsmul]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  have h5 : (5 : ℤ) • α = ((5 * Real.pi / 3 : ℝ) : Real.Angle) := by
    rw [α, ← Real.Angle.coe_zsmul]
    congr 1
    simp only [zsmul_eq_mul, Int.cast_ofNat]
    ring
  rw [h3, h5]
  rfl

private theorem distinct_multiples {a b : ℤ} (h : ¬ 6 ∣ a - b) :
    a • α ≠ b • α := by
  intro he
  apply h
  apply (alpha_zsmul_eq_zero (a - b)).mp
  rw [sub_zsmul, he, add_neg_cancel]

private theorem alpha_ne_three : point α ≠ point ((3 : ℤ) • α) := by
  apply fun h => distinct_multiples (a := 1) (b := 3) (by decide) (by
    simpa using point_injective h)

private theorem alpha_ne_five : point α ≠ point ((5 : ℤ) • α) := by
  apply fun h => distinct_multiples (a := 1) (b := 5) (by decide) (by
    simpa using point_injective h)

private theorem three_ne_five : point ((3 : ℤ) • α) ≠ point ((5 : ℤ) • α) :=
  fun h => distinct_multiples (a := 3) (b := 5) (by decide) (point_injective h)

private theorem card_X3 : X3.card = 3 := by
  rw [points_eq]
  simp [alpha_ne_three, alpha_ne_five, three_ne_five]

private theorem moment_point (a₁ a₂ b₁ b₂ : Fin 2) (a : Real.Angle) :
    point a a₁ + point a a₂ - point a b₁ - point a b₂ =
      ((a₁.val : ℤ) + a₂.val - b₁.val - b₂.val) • a := by
  fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;>
    simp [point, sub_eq_add_neg] <;> abel

private theorem design_X3 : IsDesign2 X3 := by
  classical
  refine ⟨Finset.card_pos.mp (by rw [card_X3]; decide), ?_⟩
  intro a₁ a₂ b₁ b₂
  let t : ℤ := (a₁.val : ℤ) + a₂.val - b₁.val - b₂.val
  have hsum : ∑ φ ∈ X3, ePhase (φ a₁ + φ a₂ - φ b₁ - φ b₂) =
      ePhase (t • α) + ePhase (t • (3 : ℤ) • α) + ePhase (t • (5 : ℤ) • α) := by
    rw [points_eq]
    rw [Finset.sum_insert (by simp [alpha_ne_three, alpha_ne_five]),
      Finset.sum_insert (by simp [three_ne_five]), Finset.sum_singleton]
    simp only [moment_point, t]
    ring
  have ht : t = 0 ↔ ({a₁, a₂} : Multiset (Fin 2)) = {b₁, b₂} := by
    fin_cases a₁ <;> fin_cases a₂ <;> fin_cases b₁ <;> fin_cases b₂ <;> decide
  rw [hsum, card_X3]
  by_cases hz : t = 0
  · rw [hz]
    norm_num [ht.mp hz, phase_zero]
  · have hlt : -3 < t ∧ t < 3 := by
      dsimp [t]
      omega
    have hnd : ¬ 6 ∣ 2 * t := by omega
    rw [phase_sum t hnd, mul_zero, ite_eq_right (fun h => hz (ht.mpr h))]

private theorem min_card (Y : Finset (Fin 2 → Real.Angle)) (h0 : ∀ φ ∈ Y, φ 0 = 0)
    (hY : IsDesign2 Y) : 3 ≤ Y.card := by
  classical
  let z : (Fin 2 → Real.Angle) → ℂ := fun φ => ePhase (φ 1)
  have hn0 : (Y.card : ℂ) ≠ 0 := by exact_mod_cast hY.1.card_pos.ne'
  have hne : ∀ φ, z φ ≠ 0 := fun φ => phase_ne_zero (φ 1)
  have hsum₁ : ∑ φ ∈ Y, z φ = 0 := by
    have h := hY.2 1 0 0 0
    have hdiff : ({1, 0} : Multiset (Fin 2)) ≠ {0, 0} := by decide
    rw [ite_eq_right hdiff] at h
    have hs : ∑ φ ∈ Y, ePhase (φ 1 + φ 0 - φ 0 - φ 0) = ∑ φ ∈ Y, z φ := by
      exact Finset.sum_congr rfl fun φ hφ => by simp [h0 φ hφ, z]
    rw [hs] at h
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero one_ne_zero hn0)
  have hsum₂ : ∑ φ ∈ Y, z φ ^ 2 = 0 := by
    have h := hY.2 1 1 0 0
    have hdiff : ({1, 1} : Multiset (Fin 2)) ≠ {0, 0} := by decide
    rw [ite_eq_right hdiff] at h
    have hs : ∑ φ ∈ Y, ePhase (φ 1 + φ 1 - φ 0 - φ 0) = ∑ φ ∈ Y, z φ ^ 2 := by
      exact Finset.sum_congr rfl fun φ hφ => by simp [h0 φ hφ, z, phase_add, pow_two]
    rw [hs] at h
    exact (mul_eq_zero.mp h).resolve_left (div_ne_zero one_ne_zero hn0)
  by_contra! hb
  have hcases : Y.card = 1 ∨ Y.card = 2 := by
    have hpos := hY.1.card_pos
    omega
  rcases hcases with h | h
  · obtain ⟨φ, hφ⟩ := Finset.card_eq_one.mp h
    rw [hφ, Finset.sum_singleton] at hsum₁
    exact hne φ hsum₁
  · obtain ⟨φ, ψ, hne', hY'⟩ := Finset.card_eq_two.mp h
    rw [hY', Finset.sum_pair hne'] at hsum₁ hsum₂
    have he : z ψ = -z φ := eq_neg_of_add_eq_zero_right hsum₁
    rw [he, neg_sq, ← two_mul, mul_eq_zero] at hsum₂
    exact hne φ (sq_eq_zero_iff.mp (hsum₂.resolve_left two_ne_zero))

private noncomputable def pointHom : Real.Angle →+ (Fin 2 → Real.Angle) where
  toFun := point
  map_zero' := by
    ext i
    fin_cases i <;> rfl
  map_add' := point_add

private theorem point_zsmul (k : ℤ) (a : Real.Angle) : point (k • a) = k • point a :=
  pointHom.map_zsmul k a

private theorem shifted_multiple (k : ℤ) :
    k • point ((2 : ℤ) • α) + point α = point ((2 * k + 1) • α) := by
  rw [← point_zsmul, ← point_add, ← mul_smul, mul_comm k 2]
  rw [add_zsmul, one_zsmul]

private theorem coset_X3 : IsCosetSet X3 := by
  classical
  let w := point ((2 : ℤ) • α)
  let H := AddSubgroup.zmultiples w
  refine ⟨H, point α, ?_⟩
  ext x
  rw [points_eq]
  change (∃ y ∈ H, y + point α = x) ↔ x ∈ ({point α, point ((3 : ℤ) • α),
    point ((5 : ℤ) • α)} : Finset _)
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨k, hk⟩ : ∃ k : ℤ, k • w = y := hy
    rw [← hk]
    change k • point ((2 : ℤ) • α) + point α = point α ∨ _ ∨ _
    rw [shifted_multiple]
    let b := k % 3
    have hb : 0 ≤ b ∧ b ≤ 2 := by
      dsimp [b]
      omega
    have hkb : (2 * k + 1) • α = (2 * b + 1) • α := by
      apply sub_eq_zero.mp
      rw [sub_eq_add_neg, ← sub_zsmul, alpha_zsmul_eq_zero]
      exact ⟨k / 3, by dsimp [b]; omega⟩
    rw [hkb]
    rcases (show b = 0 ∨ b = 1 ∨ b = 2 by omega) with he | he | he <;> simp [he]
  · intro hx
    have h (k : ℤ) : ∃ y ∈ H, y + point α = point ((2*k+1) • α) :=
      ⟨k • w, ⟨k, rfl⟩, shifted_multiple k⟩
    rcases hx with rfl | rfl | rfl
    · exact ⟨0, H.zero_mem, zero_add _⟩
    · exact h 1
    · exact h 2

private theorem not_subgroup_X3 : ¬ IsSubgroupSet X3 := by
  classical
  rintro ⟨H, hH⟩
  have hz : (0 : Fin 2 → Real.Angle) ∈ (↑X3 : Set (Fin 2 → Real.Angle)) :=
    hH ▸ H.zero_mem
  rw [points_eq] at hz
  have hv : (0 : Fin 2 → Real.Angle) = point 0 := by
    ext i
    fin_cases i <;> rfl
  rw [hv] at hz
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hz
  rcases hz with h | h | h
  · exact distinct_multiples (a := 0) (b := 1) (by decide) (by simpa using point_injective h)
  · exact distinct_multiples (a := 0) (b := 3) (by decide) (by simpa using point_injective h)
  · exact distinct_multiples (a := 0) (b := 5) (by decide) (by simpa using point_injective h)

theorem wishpool_solution : wishpool_target_prop :=
  ⟨card_X3, design_X3, min_card, coset_X3, not_subgroup_X3⟩
