import OMAStatements.S_oeis_a386829

open scoped BigOperators

namespace OMA.S_oeis_a386829_proof

private noncomputable def c (n k : ℕ) : ℚ := (n.choose k : ℚ) * 3 ^ k * 2 ^ (n - k)

private noncomputable def I (n : ℕ) : ℚ :=
  ∑ k ∈ Finset.range (n + 1), c n k / (2 * n + 1 - k)

private lemma sum_c (n : ℕ) : ∑ k ∈ Finset.range (n + 1), c n k = 5 ^ n := by
  simpa [c, mul_comm, mul_left_comm, mul_assoc, show (3 + 2 : ℚ) = 5 by norm_num] using
    (add_pow (3 : ℚ) 2 n).symm

private lemma a_eq_mul_I (n : ℕ) :
    (OMA.S_oeis_a386829.a n : ℚ) = (2 * n + 1) * ((2 * n).choose n : ℚ) * I n := by
  rw [OMA.S_oeis_a386829.a, I, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have h1 : (2 * n + 1) * (2 * n).choose k = (2 * n + 1).choose k * (2 * n + 1 - k) := by
    have := Nat.choose_mul (n := 2 * n + 1) (k := 2 * n) (s := k) (by omega)
    simpa [Nat.choose_succ_self_right, show 2 * n + 1 - k = 2 * n - k + 1 by omega] using this
  have h2 := Nat.choose_mul (n := 2 * n) (k := n) (s := k) hkn
  have h3 : ((2 * n + 1 - k : ℕ) : ℚ) * ((2 * n + 1).choose k : ℚ) *
      ((2 * n - k).choose (n - k) : ℚ) = (2 * n + 1) * ((2 * n).choose n : ℚ) * (n.choose k : ℚ) := by
    exact_mod_cast (by nlinarith [h1, h2] :
      (2 * n + 1 - k) * (2 * n + 1).choose k * (2 * n - k).choose (n - k) =
        (2 * n + 1) * (2 * n).choose n * n.choose k)
  rw [Nat.cast_sub (by omega)] at h3; push_cast at h3
  have hd : (2 * (n : ℚ) + 1 - k) ≠ 0 := by
    have : (k : ℚ) ≤ n := Nat.cast_le.mpr hkn; linarith
  unfold c; rw [mul_div_assoc', eq_div_iff hd]
  linear_combination 3 ^ k * 2 ^ (n - k) * h3

private lemma I_rec (m : ℕ) :
    (8 * (m : ℚ) + 12) * I (m + 1) + 9 * (m + 1 : ℚ) * I m = 7 * 5 ^ (m + 1) := by
  have hc_succ : ∀ j ≤ m, (j + 1 : ℚ) * c (m + 1) (j + 1) = 3 * (m + 1) * c m j := fun j hj => by
    have hn : (m + 1).choose (j + 1) * (j + 1) = (m + 1) * m.choose j := by
      simpa using Nat.choose_mul (n := m + 1) (k := j + 1) (s := 1) (by omega)
    have hq : ((m + 1).choose (j + 1) : ℚ) * (j + 1) = (m + 1) * (m.choose j : ℚ) := by
      exact_mod_cast hn
    unfold c; rw [show m + 1 - (j + 1) = m - j by omega, pow_succ']
    linear_combination 3 ^ j * 2 ^ (m - j) * 3 * hq
  have hc_step : ∀ j ≤ m, 2 * (j + 1 : ℚ) * c m (j + 1) = 3 * (m - j) * c m j := fun j hj => by
    unfold c
    by_cases hlt : j < m
    · have hq : (m.choose (j + 1) : ℚ) * (j + 1) = (m.choose j : ℚ) * ((m - j : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_succ_right_eq m j
      rw [Nat.cast_sub hj] at hq
      rw [show m - j = m - (j + 1) + 1 by omega, pow_succ' 2, pow_succ' 3]
      linear_combination 2 * 3 * 3 ^ j * 2 ^ (m - (j + 1)) * hq
    · have hjeq : j = m := by omega
      subst hjeq; simp
  have hsplit : (8 * (m : ℚ) + 12) * I (m + 1) =
      4 * 5 ^ (m + 1) + ∑ j ∈ Finset.range (m + 1), 12 * (m + 1) * c m j / (2 * m + 2 - j) := by
    rw [I, Finset.mul_sum]
    have h1 : ∀ k ∈ Finset.range (m + 2),
        (8 * (m : ℚ) + 12) * (c (m + 1) k / (2 * (m + 1 : ℕ) + 1 - k)) =
          4 * c (m + 1) k + 4 * k * c (m + 1) k / (2 * m + 3 - k) := fun k hk => by
      have hkm : (k : ℚ) ≤ m + 1 := by exact_mod_cast Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      push_cast; have hd : 2 * (m : ℚ) + 3 - k ≠ 0 := by linarith
      rw [show 2 * ((m : ℚ) + 1) + 1 - k = 2 * m + 3 - k by ring]
      have hA : (4 * (2 * (m : ℚ) + 3 - k) * c (m + 1) k) / (2 * m + 3 - k) = 4 * c (m + 1) k := by
        rw [div_eq_iff hd]; ring
      linear_combination hA
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, ← Finset.mul_sum, sum_c,
      Finset.sum_range_succ']
    simp only [Nat.cast_zero, mul_zero, zero_mul, zero_div, add_zero]
    congr 1; refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hs := hc_succ j hjm; push_cast
    rw [show 2 * (m : ℚ) + 3 - (j + 1) = 2 * m + 2 - j by ring]
    linear_combination 4 / (2 * (m : ℚ) + 2 - j) * hs
  let G : ℕ → ℚ := fun j => -(6 * j * c m j / (2 * m + 2 - j))
  have htel : ∑ j ∈ Finset.range (m + 1),
      (12 * (m + 1) * c m j / (2 * m + 2 - j) +
        9 * (m + 1) * c m j / (2 * m + 1 - j) - 15 * c m j) =
      ∑ j ∈ Finset.range (m + 1), (G (j + 1) - G j) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjq : (j : ℚ) ≤ m := Nat.cast_le.mpr hjm
    have hst := hc_step j hjm
    dsimp only [G]; push_cast
    have hd1 : 2 * (m : ℚ) + 2 - j ≠ 0 := by linarith
    have hd2 : 2 * (m : ℚ) + 1 - j ≠ 0 := by linarith
    rw [show 2 * (m : ℚ) + 2 - (j + 1) = 2 * m + 1 - j by ring]
    have hG1 : 6 * ((j : ℚ) + 1) * c m (j + 1) = 9 * (m - j) * c m j := by linear_combination 3 * hst
    have hA : (12 * (m + 1) * c m j - 6 * j * c m j) / (2 * m + 2 - j) = 6 * c m j := by
      rw [div_eq_iff hd1]; ring
    have hB : (9 * (m + 1) * c m j + 9 * (m - j) * c m j) / (2 * m + 1 - j) = 9 * c m j := by
      rw [div_eq_iff hd2]; ring
    rw [hG1]; linear_combination hA + hB
  have hG : ∑ j ∈ Finset.range (m + 1), (G (j + 1) - G j) = 0 := by
    rw [Finset.sum_range_sub]; simp [G, c]
  rw [hG] at htel
  have hsum : (8 * (m : ℚ) + 12) * I (m + 1) + 9 * (m + 1) * I m - 7 * 5 ^ (m + 1) =
      ∑ j ∈ Finset.range (m + 1),
        (12 * (m + 1) * c m j / (2 * m + 2 - j) +
          9 * (m + 1) * c m j / (2 * m + 1 - j) - 15 * c m j) := by
    rw [hsplit, I, Finset.mul_sum]
    have h15 : 3 * (5 : ℚ) ^ (m + 1) = ∑ j ∈ Finset.range (m + 1), 15 * c m j := by
      rw [← Finset.mul_sum, sum_c, pow_succ']; ring
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← mul_div_assoc]
    linear_combination -h15
  linear_combination hsum + htel

private lemma central_binom_succ (k : ℕ) :
    ((k + 1 : ℚ)) * ((2 * (k + 1)).choose (k + 1) : ℚ) =
      2 * (2 * k + 1) * ((2 * k).choose k : ℚ) := by
  have h1 : (2 * k + 2).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
    simpa using Nat.choose_mul (n := 2 * k + 2) (k := k + 1) (s := 1) (by omega)
  have h2 : (2 * k + 1).choose (k + 1) * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    simpa using Nat.choose_mul (n := 2 * k + 1) (k := k + 1) (s := 1) (by omega)
  have h3 : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
    simpa [show 2 * k + 1 - k = k + 1 by omega] using (Nat.choose_symm (by omega : k ≤ 2 * k + 1)).symm
  have hn : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
    rw [show 2 * (k + 1) = 2 * k + 2 by omega]; nlinarith [h1, h2, h3]
  exact_mod_cast hn

end OMA.S_oeis_a386829_proof

theorem OMA.solution : type_of% @OMA.S_oeis_a386829.main := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hI : (8 * (m : ℚ) + 20) * OMA.S_oeis_a386829_proof.I (m + 2) +
      (-31 * m - 42) * OMA.S_oeis_a386829_proof.I (m + 1) -
      45 * (m + 1) * OMA.S_oeis_a386829_proof.I m = 0 := by
    have h1 := OMA.S_oeis_a386829_proof.I_rec (m + 1)
    have h2 := OMA.S_oeis_a386829_proof.I_rec m
    push_cast at h1; rw [pow_succ' 5 (m + 1)] at h1
    linear_combination h1 - 5 * h2
  have h0 := OMA.S_oeis_a386829_proof.a_eq_mul_I (m + 2)
  have h1 := OMA.S_oeis_a386829_proof.a_eq_mul_I (m + 1)
  have h2 := OMA.S_oeis_a386829_proof.a_eq_mul_I m
  have hcb1 := OMA.S_oeis_a386829_proof.central_binom_succ (m + 1)
  have hcb0 := OMA.S_oeis_a386829_proof.central_binom_succ m
  have hq : 2 * ((m + 2 : ℕ) : ℚ) * (OMA.S_oeis_a386829.a (m + 2) : ℚ) +
      (-31 * ((m + 2 : ℕ) : ℚ) + 20) * (OMA.S_oeis_a386829.a (m + 1) : ℚ) +
      90 * (-2 * ((m + 2 : ℕ) : ℚ) + 1) * (OMA.S_oeis_a386829.a m : ℚ) = 0 := by
    push_cast at h0 h1 h2 hcb1 hcb0 ⊢
    rw [h0, h1, h2]
    linear_combination (2 * (m : ℚ) + 3) * ((2 * (m + 1)).choose (m + 1) : ℚ) * hI
      + 2 * (2 * m + 5) * OMA.S_oeis_a386829_proof.I (m + 2) * hcb1
      + 45 * (2 * m + 3) * OMA.S_oeis_a386829_proof.I m * hcb0
  exact_mod_cast hq
