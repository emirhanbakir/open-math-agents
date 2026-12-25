import OMAReductions.R_OeisA228425_conjecture_2_R2_H4_R1_H2_R1
import Mathlib

/-! Proof of `H1` for `OeisA228425.conjecture_2.R2.H4.R1.H2.R1`:
for every `n` with `214 < n ≤ 364`, there exist positive integers `x, y` with `x + y = n`
such that `Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 y` is prime. -/

namespace OeisA228425H4R1H2R1H1

private def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => n % (2 * k + 3) != 0 && noDivOdd n k

private def isPrimeFast (n : ℕ) : Bool :=
  2 < n && n < 2523 * 2523 && n % 2 != 0 && noDivOdd n 1260

private theorem noDivOdd_spec (n : ℕ) :
    ∀ k, noDivOdd n k = true → ∀ j < k, ¬ (2 * j + 3 ∣ n)
  | 0, _, _, hj => by omega
  | k + 1, h, j, hj => by
    simp only [noDivOdd, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact noDivOdd_spec n k h.2 j hlt
    · intro hdvd
      exact h.1 (Nat.mod_eq_zero_of_dvd hdvd)

private theorem prime_of_isPrimeFast (n : ℕ) (h : isPrimeFast n = true) : Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h2, hlt⟩, hodd⟩, hnd⟩ := h
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_ne2 : n.minFac ≠ 2 := by
    intro heq
    rw [heq] at hmf_dvd
    exact hodd (Nat.mod_eq_zero_of_dvd hmf_dvd)
  have hmf_odd : n.minFac % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n.minFac with h0 | h1
    · exfalso
      have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h0
      exact hmf_ne2 ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hmf_prime).mp h2dvd).symm
    · exact h1
  have hmf_lt : n.minFac < 2523 := by nlinarith
  have hj_lt : (n.minFac - 3) / 2 < 1260 := by omega
  have hj_eq : 2 * ((n.minFac - 3) / 2) + 3 = n.minFac := by omega
  have hnot := noDivOdd_spec n 1260 hnd ((n.minFac - 3) / 2) hj_lt
  rw [hj_eq] at hnot
  exact hnot hmf_dvd

private def witnesses : List ℕ :=
  [9, 7, 33, 10, 4, 2, 1, 22, 24, 19, 17, 2, 4, 11, 1, 22, 5, 7, 21, 34, 1, 7, 8, 6, 1,
   19, 1, 3, 20, 10, 24, 11, 4, 15, 41, 6, 13, 11, 24, 19, 16, 7, 1, 14, 4, 22, 5, 2, 1, 10,
   12, 31, 4, 3, 4, 7, 5, 22, 4, 7, 1, 7, 1, 15, 1, 18, 21, 2, 4, 7, 1, 7, 9, 43, 1,
   42, 4, 3, 40, 2, 4, 15, 8, 3, 16, 7, 4, 7, 1, 2, 1, 7, 8, 18, 1, 3, 9, 31, 4, 7,
   4, 11, 16, 14, 1, 18, 1, 3, 1, 22, 9, 3, 16, 3, 37, 7, 16, 67, 4, 34, 1, 2, 4, 10, 1,
   3, 13, 23, 9, 19, 49, 22, 4, 34, 1, 3, 4, 2, 4, 10, 1, 15, 4, 14, 4, 7, 1, 3, 5, 47]

private def checkWitness (i x : ℕ) : Bool :=
  let n := 215 + i
  0 < x && x < n && isPrimeFast (Nat.polygonalNumber 99 x + Nat.polygonalNumber 100 (n - x))

private def checkAll : ℕ → Bool
  | 0 => true
  | k + 1 => checkWitness k (witnesses.getD k 0) && checkAll k

private theorem checkAll_spec :
    ∀ k, checkAll k = true → ∀ i < k, checkWitness i (witnesses.getD i 0) = true
  | 0, _, _, hi => by omega
  | k + 1, h, i, hi => by
    simp only [checkAll, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact checkAll_spec k h.2 i hlt
    · exact h.1

private theorem checkAll_150 : checkAll 150 = true := by decide +kernel

end OeisA228425H4R1H2R1H1

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R2_H4_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hi : n - 215 < 150 := by omega
  have hcw := OeisA228425H4R1H2R1H1.checkAll_spec 150 OeisA228425H4R1H2R1H1.checkAll_150 (n - 215) hi
  simp only [OeisA228425H4R1H2R1H1.checkWitness, Bool.and_eq_true, decide_eq_true_eq] at hcw
  have hn : 215 + (n - 215) = n := by omega
  rw [hn] at hcw
  obtain ⟨⟨hxpos, hxltn⟩, hprime⟩ := hcw
  set x := OeisA228425H4R1H2R1H1.witnesses.getD (n - 215) 0
  refine ⟨x, n - x, hxpos, by omega, by omega,
    OeisA228425H4R1H2R1H1.prime_of_isPrimeFast _ hprime⟩
