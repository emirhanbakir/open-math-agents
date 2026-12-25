import OMAReductions.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `oeis-a230040.R1.H2.R1.H2.R1.H2.R1.H1`

Verifies hypothesis `H1` of `OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1`: for every natural number
`n` with `450 < n ≤ 600`, there exist `x, y, z : ℕ` with `x + y + z = n` and `y ≤ z` such that
`6*x - 1`, `6*y - 1`, `6*z - 1`, `6*x*y - 1`, and `6*x*z - 1` are all Sophie Germain primes.

All 150 witnesses are verified via a sound trial-division primality checker (`noDivOddFrom`) using
`decide +kernel`, with soundness proved via `Nat.minFac_sq_le_self`.
-/

namespace OMA.P_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H1

open OMA.S_oeis_a230040

private def noDivOddFrom (n d : ℕ) : ℕ → Bool
  | 0 => true
  | fuel + 1 =>
    if n < d * d then true
    else (n % d != 0) && noDivOddFrom n (d + 2) fuel

private lemma noDivOddFrom_spec (n d fuel : ℕ) (h : noDivOddFrom n d fuel = true) :
    ∀ k, k < fuel → (d + 2 * k) * (d + 2 * k) ≤ n → ¬ (d + 2 * k ∣ n) := by
  induction fuel generalizing d with
  | zero => intro k hk; omega
  | succ fuel ih =>
    unfold noDivOddFrom at h
    split_ifs at h with hlt
    · intro k _ hsq
      have : d * d ≤ (d + 2 * k) * (d + 2 * k) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      intro k hk hsq
      cases k with
      | zero =>
        simp only [Nat.mul_zero, Nat.add_zero]
        intro hdvd; exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)
      | succ k =>
        have hrew : d + 2 * (k + 1) = (d + 2) + 2 * k := by omega
        rw [hrew] at hsq ⊢
        exact ih (d + 2) h.2 k (by omega) hsq

private def isPrimeFast (n : ℕ) : Bool :=
  (n == 2) || (2 < n && (n % 2 != 0) && (n < 267289) && noDivOddFrom n 3 258)

private lemma isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : Nat.Prime n := by
  unfold isPrimeFast at h
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne,
    ne_eq] at h
  rcases h with rfl | ⟨⟨⟨h2, hodd⟩, hlt⟩, hno⟩
  · exact Nat.prime_two
  · by_contra hnp
    have hne1 : n ≠ 1 := by omega
    have hmf_prime : Nat.Prime n.minFac := Nat.minFac_prime hne1
    have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
    have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
    have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
    have hmf_ne2 : n.minFac ≠ 2 := by
      intro heq
      rw [heq] at hmf_dvd
      exact hodd (Nat.mod_eq_zero_of_dvd hmf_dvd)
    have hmf_odd : n.minFac % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one n.minFac with h0 | h1
      · have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h0
        rcases (Nat.dvd_prime hmf_prime).mp h2dvd with h21 | h2eq
        · omega
        · exact absurd h2eq.symm hmf_ne2
      · exact h1
    have hmf_le : n.minFac ≤ 516 := by nlinarith
    have hk_lt : (n.minFac - 3) / 2 < 258 := by omega
    have hform : 3 + 2 * ((n.minFac - 3) / 2) = n.minFac := by omega
    have hmf_mul : n.minFac * n.minFac ≤ n := by nlinarith
    have hndvd := noDivOddFrom_spec n 3 258 hno ((n.minFac - 3) / 2) hk_lt
      (by rw [hform]; exact hmf_mul)
    rw [hform] at hndvd
    exact hndvd hmf_dvd

private def isSGFast (p : ℕ) : Bool :=
  isPrimeFast p && isPrimeFast (2 * p + 1)

private lemma isSGFast_sound (p : ℕ) (h : isSGFast p = true) : IsSophieGermain p := by
  simp only [isSGFast, Bool.and_eq_true] at h
  exact ⟨isPrimeFast_sound p h.1, isPrimeFast_sound (2 * p + 1) h.2⟩

private def checkOne (n x y : ℕ) : Bool :=
  let z := n - x - y
  (x + y + z == n) && (y ≤ z) &&
  isSGFast (6 * x - 1) && isSGFast (6 * y - 1) && isSGFast (6 * z - 1) &&
  isSGFast (6 * x * y - 1) && isSGFast (6 * x * z - 1)

private lemma checkOne_sound (n x y : ℕ) (h : checkOne n x y = true) :
    ∃ x' y' z' : ℕ, x' + y' + z' = n ∧ y' ≤ z' ∧
      IsSophieGermain (6 * x' - 1) ∧ IsSophieGermain (6 * y' - 1) ∧
      IsSophieGermain (6 * z' - 1) ∧ IsSophieGermain (6 * x' * y' - 1) ∧
      IsSophieGermain (6 * x' * z' - 1) := by
  simp only [checkOne, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  exact ⟨x, y, n - x - y, h.1.1.1.1.1.1, h.1.1.1.1.1.2,
    isSGFast_sound _ h.1.1.1.1.2, isSGFast_sound _ h.1.1.1.2,
    isSGFast_sound _ h.1.1.2, isSGFast_sound _ h.1.2, isSGFast_sound _ h.2⟩

private def checkFrom (n : ℕ) : List (ℕ × ℕ) → Bool
  | [] => true
  | (x, y) :: rest => checkOne n x y && checkFrom (n + 1) rest

private lemma checkFrom_sound (start : ℕ) (ws : List (ℕ × ℕ)) (h : checkFrom start ws = true) :
    ∀ n, start ≤ n → n < start + ws.length →
      ∃ x y z : ℕ, x + y + z = n ∧ y ≤ z ∧
        IsSophieGermain (6 * x - 1) ∧ IsSophieGermain (6 * y - 1) ∧
        IsSophieGermain (6 * z - 1) ∧ IsSophieGermain (6 * x * y - 1) ∧
        IsSophieGermain (6 * x * z - 1) := by
  induction ws generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons p rest ih =>
    rcases p with ⟨x, y⟩
    simp only [checkFrom, Bool.and_eq_true] at h
    intro n h1 h2
    rcases Nat.eq_or_lt_of_le h1 with rfl | hlt
    · exact checkOne_sound start x y h.1
    · exact ih (start + 1) h.2 n (by omega) (by simp at h2; omega)

private def witnesses_1 : List (ℕ × ℕ) := [
  (1, 1), (1, 1), (1, 2), (1, 4), (1, 4), (1, 5), (1, 7), (1, 7), (1, 1), (1, 2),
  (1, 1), (1, 2), (1, 5), (1, 4), (1, 5), (1, 15), (1, 7), (1, 42), (1, 9), (1, 19),
  (1, 60), (1, 1), (1, 2), (1, 14), (1, 4), (1, 5), (1, 19), (1, 7), (1, 19), (1, 9),
  (1, 30), (1, 22), (1, 32), (2, 235), (1, 14), (1, 1), (1, 2), (1, 30), (1, 4), (1, 5),
  (1, 40), (1, 1), (1, 2), (1, 9), (1, 4), (1, 1), (1, 1), (1, 2), (1, 4), (1, 4)
]

private def witnesses_2 : List (ℕ × ℕ) := [
  (1, 5), (1, 7), (1, 7), (1, 9), (1, 9), (1, 1), (1, 2), (1, 82), (1, 4), (1, 5),
  (1, 15), (1, 7), (1, 22), (1, 9), (1, 19), (1, 170), (1, 22), (1, 22), (1, 14), (1, 15),
  (1, 30), (1, 72), (1, 32), (1, 19), (1, 29), (1, 30), (1, 22), (1, 32), (1, 184), (1, 39),
  (1, 40), (1, 47), (1, 42), (1, 29), (1, 30), (1, 40), (1, 32), (1, 42), (1, 114), (1, 49),
  (1, 70), (1, 47), (1, 47), (1, 39), (1, 40), (1, 120), (1, 42), (450, 49), (1, 99), (1, 99)
]

private def witnesses_3 : List (ℕ × ℕ) := [
  (1, 60), (1, 1), (1, 2), (1, 49), (1, 4), (1, 5), (1, 1), (1, 2), (1, 74), (1, 4),
  (1, 5), (1, 1), (1, 2), (1, 114), (1, 4), (1, 5), (1, 1), (1, 2), (1, 74), (1, 4),
  (1, 1), (1, 2), (1, 7), (1, 4), (1, 5), (1, 15), (1, 1), (1, 2), (1, 9), (1, 4),
  (1, 5), (1, 124), (1, 7), (1, 1), (1, 2), (1, 30), (1, 4), (1, 5), (1, 19), (1, 7),
  (1, 15), (1, 1), (1, 2), (1, 99), (1, 4), (1, 5), (1, 14), (1, 7), (1, 29), (1, 9)
]

private theorem witnesses_1_ok : checkFrom 451 witnesses_1 = true := by
  decide +kernel

private theorem witnesses_2_ok : checkFrom 501 witnesses_2 = true := by
  decide +kernel

private theorem witnesses_3_ok : checkFrom 551 witnesses_3 = true := by
  decide +kernel

private theorem witnesses_1_len : witnesses_1.length = 50 := rfl
private theorem witnesses_2_len : witnesses_2.length = 50 := rfl
private theorem witnesses_3_len : witnesses_3.length = 50 := rfl

theorem main : OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi _
  by_cases h1 : n ≤ 500
  · exact checkFrom_sound 451 witnesses_1 witnesses_1_ok n (by omega)
      (by rw [witnesses_1_len]; omega)
  · by_cases h2 : n ≤ 550
    · exact checkFrom_sound 501 witnesses_2 witnesses_2_ok n (by omega)
        (by rw [witnesses_2_len]; omega)
    · exact checkFrom_sound 551 witnesses_3 witnesses_3_ok n (by omega)
        (by rw [witnesses_3_len]; omega)

end OMA.P_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a230040_R1_H2_R1_H2_R1_H2_R1.H1 :=
  OMA.P_oeis_a230040_R1_H2_R1_H2_R1_H2_R1_H1.main
