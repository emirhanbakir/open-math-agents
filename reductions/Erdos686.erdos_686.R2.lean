import FormalConjectures.ErdosProblems.«686»

/-!
# Reduction of Erdős Problem 686 via Pell-Chebyshev k = 2 squares and k = 3 witnesses

We prove unconditionally (using only standard axioms):
1. Every non-square `N >= 2` is representable with `k = 2` via Pell units of `X^2 - N * Y^2 = 1`.
2. Every square `N = a^2` where `a` lies in the two-parameter `k = 2` Pell-Chebyshev recurrence
   `(z.1, z.2) |-> (2 * (2 * n + 3) * z.1 - z.2, z.1)` starting from `(1, 0)` at iterate `j >= 1`
   is representable with `k = 2`. In particular, `j = 1` gives `a = 4 * n + 6`, settling every
   `a ≡ 2 (mod 4)` with `a >= 6`, and higher iterates settle infinitely many `a ≡ 0, 1, 3 (mod 4)`.
3. Five explicit `k = 3` square witnesses:
   - `a = 3` (`N = 9`, `n = 11`, `m = 25`),
   - `a = 4` (`N = 16`, `n = 4`, `m = 13`),
   - `a = 140` (`N = 19600`, `n = 0`, `m = 47`),
   - `a = 1189` (`N = 1413721`, `n = 13`, `m = 1679`),
   - `a = 4756` (`N = 22619536`, `n = 4`, `m = 1679`).

The remaining open frontier splits into three independent hypotheses:
- `H1`: the standalone case `N = 4` (the sole remaining `a ≡ 2 (mod 4)` case),
- `H2`: remaining odd roots `a >= 5` outside the `k = 2` Pell-Chebyshev family and `a ≠ 1189`,
- `H3`: remaining roots `a >= 8` divisible by `4` outside the `k = 2` Pell-Chebyshev family
  and `a ∉ {140, 4756}`.
-/

-- Reduction Erdos686.erdos_686.R2 of Erdős Problem 686
-- Credit: @emirhanbakir

namespace OMA.R_Erdos686_erdos_686_R2

open Finset

private lemma rep_k2_of_mul_eq {N n m : ℕ} (hmn : n + 2 ≤ m)
    (heq : N * ((n + 1) * (n + 2)) = (m + 1) * (m + 2)) :
    ∃ᵉ (k ≥ 2) (n' : ℕ) (m' ≥ n' + k),
      (N : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m' + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n' + i) : ℕ) : ℚ) := by
  refine ⟨2, le_rfl, n, m, hmn, ?_⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
  have hden : (((n + 1) * (n + 2) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  exact_mod_cast heq

private lemma non_square_rep {N : ℕ} (hN : 2 ≤ N) (hnsq : ¬ IsSquare N) :
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      (N : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) := by
  have hN_int_nsq : ¬ IsSquare (N : ℤ) := by
    rintro ⟨r, hr⟩
    apply hnsq
    refine ⟨r.natAbs, ?_⟩
    have h1 : (r.natAbs : ℤ) * (r.natAbs : ℤ) = r * r := by
      rw [← sq, ← sq, Int.natAbs_sq]
    exact_mod_cast (h1.trans hr.symm).symm
  obtain ⟨u, v, huv, hv0⟩ := Pell.exists_of_not_isSquare (by omega : (0 : ℤ) < (N : ℤ)) hN_int_nsq
  let u₀ : ℕ := u.natAbs
  let v₀ : ℕ := v.natAbs
  have hv₀_pos : 1 ≤ v₀ := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hv0)
  have hpell0 : u₀ ^ 2 = 1 + N * v₀ ^ 2 := by
    have h1 : (u₀ : ℤ) ^ 2 - (N : ℤ) * (v₀ : ℤ) ^ 2 = 1 := by
      dsimp only [u₀, v₀]
      rw [Int.natAbs_sq, Int.natAbs_sq]
      exact huv
    have h2 : (u₀ : ℤ) ^ 2 = 1 + (N : ℤ) * (v₀ : ℤ) ^ 2 := by linarith
    exact_mod_cast h2
  have hu₀_ge2 : 2 ≤ u₀ := by nlinarith
  let U : ℕ := u₀ ^ 2 + N * v₀ ^ 2
  let V : ℕ := 2 * u₀ * v₀
  have hUV : U ^ 2 = 1 + N * V ^ 2 := by
    have h1 : (U : ℤ) ^ 2 - (N : ℤ) * (V : ℤ) ^ 2 = ((u₀ : ℤ) ^ 2 - (N : ℤ) * (v₀ : ℤ) ^ 2) ^ 2 := by
      dsimp only [U, V]; push_cast; ring
    have h2 : (u₀ : ℤ) ^ 2 - (N : ℤ) * (v₀ : ℤ) ^ 2 = 1 := by
      have : (u₀ : ℤ) ^ 2 = 1 + (N : ℤ) * (v₀ : ℤ) ^ 2 := by exact_mod_cast hpell0
      linarith
    rw [h2, one_pow] at h1
    have h3 : (U : ℤ) ^ 2 = 1 + (N : ℤ) * (V : ℤ) ^ 2 := by linarith
    exact_mod_cast h3
  have hV_ge4 : 4 ≤ V := by dsimp only [V]; nlinarith
  have hU_ge6 : 6 ≤ U := by dsimp only [U]; nlinarith
  have hU_odd : U % 2 = 1 := by
    have hsq : U ^ 2 % 2 = 1 := by
      have hV_even : 2 ∣ V := ⟨u₀ * v₀, by dsimp only [V]; ring⟩
      obtain ⟨t, ht⟩ := hV_even
      have hU2 : U ^ 2 = 1 + 2 * (2 * N * t ^ 2) := by rw [hUV, ht]; ring
      omega
    rcases Nat.mod_two_eq_zero_or_one U with h0 | h1
    · exfalso; rw [sq, Nat.mul_mod, h0] at hsq; omega
    · exact h1
  let X : ℕ := U + N * V
  let Y : ℕ := U + V
  have hV_even : V % 2 = 0 := by
    have : V = 2 * (u₀ * v₀) := by dsimp only [V]; ring
    omega
  have hX_odd : X % 2 = 1 := by
    dsimp only [X]
    rw [Nat.add_mod, Nat.mul_mod, hV_even, hU_odd]
    simp
  have hY_odd : Y % 2 = 1 := by
    dsimp only [Y]
    omega
  have hY_ge3 : 3 ≤ Y := by dsimp only [Y]; omega
  have hX_ge : Y + 4 ≤ X := by dsimp only [X, Y]; nlinarith
  let n : ℕ := (Y - 3) / 2
  let m : ℕ := (X - 3) / 2
  have hn_eq : 2 * n + 3 = Y := by dsimp only [n]; omega
  have hm_eq : 2 * m + 3 = X := by dsimp only [m]; omega
  have hmn : n + 2 ≤ m := by omega
  have hXY_int : (X : ℤ) ^ 2 - 1 = (N : ℤ) * ((Y : ℤ) ^ 2 - 1) := by
    have hUVz : (U : ℤ) ^ 2 - (N : ℤ) * (V : ℤ) ^ 2 = 1 := by
      have : (U : ℤ) ^ 2 = 1 + (N : ℤ) * (V : ℤ) ^ 2 := by exact_mod_cast hUV
      linarith
    dsimp only [X, Y]
    push_cast
    nlinarith [hUVz]
  have hmul : N * ((n + 1) * (n + 2)) = (m + 1) * (m + 2) := by
    have h1 : 4 * ((m : ℤ) + 1) * ((m : ℤ) + 2) = (X : ℤ) ^ 2 - 1 := by
      have hmz : 2 * (m : ℤ) + 3 = (X : ℤ) := by exact_mod_cast hm_eq
      rw [← hmz]; ring
    have h2 : 4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) = (Y : ℤ) ^ 2 - 1 := by
      have hnz : 2 * (n : ℤ) + 3 = (Y : ℤ) := by exact_mod_cast hn_eq
      rw [← hnz]; ring
    have h3 : (N : ℤ) * (((n : ℤ) + 1) * ((n : ℤ) + 2)) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
      rw [← h1, ← h2] at hXY_int
      linarith
    exact_mod_cast h3
  exact rep_k2_of_mul_eq hmn hmul

private lemma pell_chebyshev_inv (n j : ℕ) :
    let c : ℤ := 2 * (n : ℤ) + 3
    let z := (fun p : ℤ × ℤ => (2 * c * p.1 - p.2, p.1))^[j] (1, 0)
    z.1 ^ 2 - 2 * c * z.1 * z.2 + z.2 ^ 2 = 1 ∧ 0 ≤ z.2 ∧ z.2 < z.1 := by
  induction j with
  | zero =>
    simp only [Function.iterate_zero, id_eq]
    omega
  | succ j ih =>
    dsimp only at ih ⊢
    rw [Function.iterate_succ_apply']
    dsimp only
    rcases ih with ⟨hquad, h0, hlt⟩
    have hc : 3 ≤ 2 * (n : ℤ) + 3 := by omega
    refine ⟨by nlinarith, by omega, by nlinarith⟩

private lemma pell_chebyshev_ge_two_c (n j : ℕ) (hj : 1 ≤ j) :
    let c : ℤ := 2 * (n : ℤ) + 3
    2 * c ≤ ((fun p : ℤ × ℤ => (2 * c * p.1 - p.2, p.1))^[j] (1, 0)).1 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  induction k with
  | zero =>
    simp only [zero_add, Function.iterate_one]
    omega
  | succ k ih =>
    have hinv := pell_chebyshev_inv n (k + 1)
    have hprev := ih (by omega)
    dsimp only at hinv hprev ⊢
    rw [Nat.succ_add, Function.iterate_succ_apply']
    dsimp only
    have hc : 3 ≤ 2 * (n : ℤ) + 3 := by omega
    nlinarith [hinv.2.1, hinv.2.2, hprev]

private lemma square_of_pell_chebyshev {a n j : ℕ} (hj : 1 ≤ j)
    (heq : ((fun p : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * p.1 - p.2, p.1))^[j] (1, 0)).1 = (a : ℤ)) :
    ∃ᵉ (k ≥ 2) (n' : ℕ) (m ≥ n' + k),
      ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n' + i) : ℕ) : ℚ) := by
  set c : ℤ := 2 * (n : ℤ) + 3
  set z := (fun p : ℤ × ℤ => (2 * c * p.1 - p.2, p.1))^[j] (1, 0)
  have hinv := pell_chebyshev_inv n j
  have hge := pell_chebyshev_ge_two_c n j hj
  dsimp only [c, z] at hinv hge heq ⊢
  rcases hinv with ⟨hquad, hz2_nonneg, hz2_lt⟩
  set X : ℤ := c * z.1 - z.2
  have hX_sq : X ^ 2 - 1 = z.1 ^ 2 * (c ^ 2 - 1) := by
    dsimp only [X]
    nlinarith [hquad]
  have hc_sq : c ^ 2 - 1 = 4 * ((n : ℤ) + 1) * ((n : ℤ) + 2) := by
    dsimp only [c]
    ring
  have hX_ge : 2 * ((n : ℤ) + 2) + 3 ≤ X := by
    have hc3 : 3 ≤ c := by dsimp only [c]; omega
    dsimp only [X]
    nlinarith
  have hX_odd : X % 2 = 1 := by
    have hsq_mod : X ^ 2 % 2 = 1 := by
      have hX2 : X ^ 2 = 1 + 2 * (2 * ((n : ℤ) + 1) * ((n : ℤ) + 2) * z.1 ^ 2) := by
        linarith [hX_sq, hc_sq]
      rw [hX2]
      omega
    rcases Int.emod_two_eq_zero_or_one X with h0 | h1
    · exfalso
      have : X ^ 2 % 2 = 0 := by rw [sq, Int.mul_emod, h0]; norm_num
      omega
    · exact h1
  let m : ℕ := ((X - 3) / 2).toNat
  have hm_eq : (2 : ℤ) * (m : ℤ) + 3 = X := by
    have hX3 : 0 ≤ X - 3 := by omega
    have hdiv : 2 * ((X - 3) / 2) = X - 3 := by omega
    have hto : (((X - 3) / 2).toNat : ℤ) = (X - 3) / 2 := Int.toNat_of_nonneg (by omega)
    dsimp only [m]
    linarith
  have hm_ge : n + 2 ≤ m := by
    have : (n : ℤ) + 2 ≤ (m : ℤ) := by linarith [hm_eq, hX_ge]
    exact_mod_cast this
  have hmul : a ^ 2 * ((n + 1) * (n + 2)) = (m + 1) * (m + 2) := by
    have h1 : 4 * ((m : ℤ) + 1) * ((m : ℤ) + 2) = X ^ 2 - 1 := by
      rw [← hm_eq]; ring
    rw [hX_sq, hc_sq, heq] at h1
    have h2 : (a : ℤ) ^ 2 * (((n : ℤ) + 1) * ((n : ℤ) + 2)) = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
      linarith
    exact_mod_cast h2
  exact rep_k2_of_mul_eq hm_ge hmul

private lemma witness_k3 (a n m : ℕ) (hmn : n + 3 ≤ m)
    (heq : a ^ 2 * ((n + 1) * (n + 2) * (n + 3)) = (m + 1) * (m + 2) * (m + 3)) :
    ∃ᵉ (k ≥ 2) (n' : ℕ) (m' ≥ n' + k),
      ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m' + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n' + i) : ℕ) : ℚ) := by
  refine ⟨3, by decide, n, m, hmn, ?_⟩
  simp only [Finset.prod_Icc_succ_top (by decide : 1 ≤ 3),
    Finset.prod_Icc_succ_top (by decide : 1 ≤ 2), Finset.Icc_self, Finset.prod_singleton]
  have hden : (((n + 1) * (n + 2) * (n + 3) : ℕ) : ℚ) ≠ 0 := by positivity
  rw [eq_div_iff hden]
  exact_mod_cast heq

private lemma square_a_mod4_eq2 {a : ℕ} (ha6 : 6 ≤ a) (hmod : a % 4 = 2) :
    ∃ᵉ (k ≥ 2) (n : ℕ) (m ≥ n + k),
      ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ) := by
  let s : ℕ := (a - 6) / 4
  have has : a = 4 * s + 6 := by omega
  refine square_of_pell_chebyshev (a := a) (n := s) (j := 1) le_rfl ?_
  simp only [Function.iterate_one]
  omega

/-- The standalone open case `N = 4` (the sole remaining `a ≡ 2 (mod 4)` square). -/
def H1 : Prop :=
  ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n + k),
    (4 : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
      ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)

/-- Remaining odd square roots `a >= 5` not covered by the `k = 2` Pell-Chebyshev family
or the `k = 3` witness `a = 1189`. -/
def H2 : Prop :=
  ∀ a : ℕ, 5 ≤ a → Odd a → a ≠ 1189 →
    (∀ n j : ℕ, 1 ≤ j →
      ((fun z : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * z.1 - z.2, z.1))^[j] (1, 0)).1 ≠ (a : ℤ)) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n + k),
      ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)

/-- Remaining square roots `a >= 8` divisible by `4` not covered by the `k = 2` Pell-Chebyshev
family or the `k = 3` witnesses `a = 140, 4756`. -/
def H3 : Prop :=
  ∀ a : ℕ, 8 ≤ a → 4 ∣ a → a ≠ 140 → a ≠ 4756 →
    (∀ n j : ℕ, 1 ≤ j →
      ((fun z : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * z.1 - z.2, z.1))^[j] (1, 0)).1 ≠ (a : ℤ)) →
    ∃ᵉ (k ≥ 3) (n : ℕ) (m ≥ n + k),
      ((a ^ 2 : ℕ) : ℚ) = ((∏ i ∈ Finset.Icc 1 k, (m + i) : ℕ) : ℚ) /
        ((∏ i ∈ Finset.Icc 1 k, (n + i) : ℕ) : ℚ)

theorem main : H1 → H2 → H3 → type_of% @Erdos686.erdos_686 := by
  intro hfour hodd hdiv4 N hN
  by_cases hsq : IsSquare N
  · obtain ⟨a, rfl⟩ := hsq
    have hsq_eq : a * a = a ^ 2 := (sq a).symm
    rw [hsq_eq] at hN ⊢
    have ha2 : 2 ≤ a := by nlinarith
    by_cases hpell : ∃ n j : ℕ, 1 ≤ j ∧
        ((fun p : ℤ × ℤ => (2 * (2 * (n : ℤ) + 3) * p.1 - p.2, p.1))^[j] (1, 0)).1 = (a : ℤ)
    · obtain ⟨n, j, hj, heq⟩ := hpell
      exact square_of_pell_chebyshev hj heq
    push Not at hpell
    by_cases h3 : a = 3
    · subst h3
      exact witness_k3 3 11 25 (by decide) (by decide)
    by_cases h4 : a = 4
    · subst h4
      exact witness_k3 4 4 13 (by decide) (by decide)
    by_cases h140 : a = 140
    · subst h140
      exact witness_k3 140 0 47 (by decide) (by decide)
    by_cases h1189 : a = 1189
    · subst h1189
      exact witness_k3 1189 13 1679 (by decide) (by decide)
    by_cases h4756 : a = 4756
    · subst h4756
      exact witness_k3 4756 4 1679 (by decide) (by decide)
    by_cases h2 : a = 2
    · subst h2
      obtain ⟨k, hk, n, m, hmn, heq⟩ := hfour
      exact ⟨k, by omega, n, m, hmn, heq⟩
    have hmod : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases hmod with h0 | h1 | hm2 | h3'
    · have ha8 : 8 ≤ a := by omega
      have hdvd : 4 ∣ a := Nat.dvd_of_mod_eq_zero h0
      obtain ⟨k, hk, n, m, hmn, heq⟩ := hdiv4 a ha8 hdvd h140 h4756 hpell
      exact ⟨k, by omega, n, m, hmn, heq⟩
    · have ha5 : 5 ≤ a := by omega
      have haodd : Odd a := ⟨a / 2, by omega⟩
      obtain ⟨k, hk, n, m, hmn, heq⟩ := hodd a ha5 haodd h1189 hpell
      exact ⟨k, by omega, n, m, hmn, heq⟩
    · have ha6 : 6 ≤ a := by omega
      exact square_a_mod4_eq2 ha6 hm2
    · have ha5 : 5 ≤ a := by omega
      have haodd : Odd a := ⟨a / 2, by omega⟩
      obtain ⟨k, hk, n, m, hmn, heq⟩ := hodd a ha5 haodd h1189 hpell
      exact ⟨k, by omega, n, m, hmn, heq⟩
  · exact non_square_rep hN hsq

end OMA.R_Erdos686_erdos_686_R2
