import OMAReductions.R_OeisA228425_conjecture_2_R2_H3_R1_H2_R1
import Mathlib

/-!
Proof of `OeisA228425.conjecture_2.R2.H3.R1.H2.R1.H1`: for every `n` with `214 < n ≤ 364`,
there exist positive integers `x` and `y` with `x + y = n` such that
`Nat.polygonalNumber 39 x + Nat.polygonalNumber 40 y` is prime.

We supply an explicit list of `x` witnesses for `n = 215, ..., 364` (taking `y = n - x`) and
verify all 150 cases in the kernel via odd trial division up to `1561` (every resulting prime
is `< 1560 ^ 2`).
-/

namespace OMA.P_OeisA228425_conjecture_2_R2_H3_R1_H2_R1_H1

private def noDivOdd (n : ℕ) : ℕ → Bool
  | 0 => true
  | k + 1 => (n % (2 * k + 3) != 0) && noDivOdd n k

private lemma noDivOdd_spec (n k : ℕ) (h : noDivOdd n k = true) :
    ∀ j < k, ¬ (2 * j + 3 ∣ n) := by
  induction k with
  | zero => intro j hj; omega
  | succ k ih =>
    simp only [noDivOdd, Bool.and_eq_true, bne_iff_ne, ne_eq, ← Nat.dvd_iff_mod_eq_zero] at h
    intro j hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
    · exact ih h.2 j hlt
    · exact h.1

private def isPrimeFast (n : ℕ) : Bool :=
  (3 ≤ n) && (n % 2 != 0) && (n < 1560 * 1560) && noDivOdd n 781

private lemma isPrimeFast_sound (n : ℕ) (h : isPrimeFast n = true) : Nat.Prime n := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  obtain ⟨⟨⟨h3, hodd⟩, hlt⟩, hnd⟩ := h
  by_contra hnp
  have hne1 : n ≠ 1 := by omega
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime hne1
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac * n.minFac ≤ n := by
    simpa [sq] using Nat.minFac_sq_le_self (by omega) hnp
  have hmf_lt : n.minFac < 1560 := by nlinarith
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_odd : n.minFac % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one n.minFac with h0 | h1
    · have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h0
      exact absurd (dvd_trans h2dvd hmf_dvd) (by rwa [Nat.dvd_iff_mod_eq_zero])
    · exact h1
  set j := (n.minFac - 3) / 2
  have hj_lt : j < 781 := by omega
  have hj_eq : 2 * j + 3 = n.minFac := by omega
  have hnot := noDivOdd_spec n 781 hnd j hj_lt
  rw [hj_eq] at hnot
  exact hnot hmf_dvd

private def witnesses : List ℕ :=
  [ 12, 2, 1, 39, 37, 7, 1, 22, 40, 10, 8, 7, 1, 26, 4,
    99, 5, 2, 13, 11, 1, 75, 16, 26, 16, 2, 12, 7, 1, 7,
    12, 2, 12, 10, 5, 18, 12, 26, 1, 27, 13, 3, 4, 23, 12,
    6, 13, 7, 4, 46, 21, 3, 1, 3, 1, 2, 1, 19, 1, 7,
    16, 14, 1, 30, 20, 19, 4, 19, 5, 6, 8, 14, 9, 10, 1,
    18, 5, 18, 13, 10, 12, 39, 4, 10, 4, 23, 1, 34, 1, 14,
    24, 47, 8, 19, 5, 2, 4, 34, 4, 42, 41, 2, 4, 11, 1,
    46, 1, 2, 13, 34, 4, 6, 1, 15, 72, 23, 5, 3, 4, 26,
    12, 22, 4, 10, 17, 6, 4, 7, 1, 10, 4, 2, 1, 34, 37,
    66, 4, 2, 1, 14, 1, 7, 64, 11, 21, 2, 9, 58, 5, 6 ]

private def checkList (n : ℕ) : List ℕ → Bool
  | [] => true
  | x :: xs =>
    let y := n - x
    (0 < x) && (0 < y) && (x + y == n) &&
      isPrimeFast (Nat.polygonalNumber 39 x + Nat.polygonalNumber 40 y) &&
      checkList (n + 1) xs

private lemma checkList_spec (start : ℕ) (xs : List ℕ) (h : checkList start xs = true) :
    ∀ n, start ≤ n → n < start + xs.length →
      ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧
        Nat.Prime (Nat.polygonalNumber 39 x + Nat.polygonalNumber 40 y) := by
  induction xs generalizing start with
  | nil => intro n h1 h2; simp at h2; omega
  | cons x xs ih =>
    simp only [checkList, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hx, hy⟩, hxy⟩, hp⟩, hrest⟩ := h
    intro n hlo hhi
    rcases Nat.eq_or_lt_of_le hlo with rfl | hlt
    · exact ⟨x, start - x, hx, hy, hxy, isPrimeFast_sound _ hp⟩
    · exact ih (start + 1) hrest n (by omega) (by simp at hhi; omega)

private theorem checkList_ok : checkList 215 witnesses = true := by
  decide +kernel

end OMA.P_OeisA228425_conjecture_2_R2_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_OeisA228425_conjecture_2_R2_H3_R1_H2_R1.H1 := by
  intro n hlo hhi
  have hlen : OMA.P_OeisA228425_conjecture_2_R2_H3_R1_H2_R1_H1.witnesses.length = 150 := rfl
  exact OMA.P_OeisA228425_conjecture_2_R2_H3_R1_H2_R1_H1.checkList_spec 215 _
    OMA.P_OeisA228425_conjecture_2_R2_H3_R1_H2_R1_H1.checkList_ok n (by omega) (by omega)
