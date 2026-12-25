import OMAReductions.R_OeisA237720_conjecture_1_R2_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
# Proof of `OeisA237720.conjecture_1.R2.H2.R1.H2.R1.H2.R1.H1`

Verifies that for every natural number `u` with `300 < u ≤ 450`, there exists a prime `p`
satisfying `u ^ 2 < p < (u + 1) ^ 2`, using explicit offsets `dp` (`p = u ^ 2 + dp`) and
kernel-verified binary-split trial division up to `513`.
-/

namespace OeisA237720H1Proof

private def noDivRange (n : ℕ) : ℕ → ℕ → Bool
  | 0, j => n % (2 * j + 3) != 0
  | d + 1, j => noDivRange n d j && noDivRange n d (j + 2 ^ d)

private theorem noDivRange_spec (n : ℕ) :
    ∀ d lo j, lo ≤ j → j < lo + 2 ^ d → noDivRange n d lo = true → n % (2 * j + 3) ≠ 0
  | 0, lo, j, hlo, hhi, h => by
    simp only [noDivRange, bne_iff_ne, ne_eq] at h
    have heq : j = lo := by omega
    rwa [heq]
  | d + 1, lo, j, hlo, hhi, h => by
    simp only [noDivRange, Bool.and_eq_true] at h
    by_cases hlt : j < lo + 2 ^ d
    · exact noDivRange_spec n d lo j hlo hlt h.1
    · exact noDivRange_spec n d (lo + 2 ^ d) j (by omega)
        (by rw [Nat.pow_succ] at hhi; omega) h.2

private def isPrimeFast (n : ℕ) : Bool :=
  decide (2 ≤ n) && (n % 2 != 0) && noDivRange n 8 0

private theorem isPrimeFast_spec (n : ℕ) (hlt : n < 451 ^ 2) (h : isPrimeFast n = true) :
    n.Prime := by
  simp only [isPrimeFast, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq] at h
  rcases h with ⟨⟨h2, hodd⟩, hno⟩
  by_contra hnp
  have hmf_prime : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hmf_dvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmf_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf_two : 2 ≤ n.minFac := hmf_prime.two_le
  have hmf_lt : n.minFac < 451 := by nlinarith
  have hmf_ne2 : n.minFac ≠ 2 := by
    intro heq
    rw [heq] at hmf_dvd
    exact hodd (Nat.mod_eq_zero_of_dvd hmf_dvd)
  have hmf_odd : n.minFac % 2 = 1 := by
    rcases hmf_prime.eq_two_or_odd with h | h
    · exact absurd h hmf_ne2
    · exact h
  have hj : (n.minFac - 3) / 2 < 0 + 2 ^ 8 := by omega
  have hval : 2 * ((n.minFac - 3) / 2) + 3 = n.minFac := by omega
  have hndvd := noDivRange_spec n 8 0 ((n.minFac - 3) / 2) (Nat.zero_le _) hj hno
  rw [hval] at hndvd
  exact hndvd (Nat.mod_eq_zero_of_dvd hmf_dvd)

private def checkFrom : ℕ → List ℕ → Bool
  | _, [] => true
  | u, dp :: rest =>
    let p := u ^ 2 + dp
    decide (0 < dp) && decide (p < (u + 1) ^ 2) && decide (p < 451 ^ 2) &&
      isPrimeFast p && checkFrom (u + 1) rest

private theorem checkFrom_spec :
    ∀ (u : ℕ) (l : List ℕ), checkFrom u l = true →
      ∀ k, k < l.length →
        ∃ p : ℕ, p.Prime ∧ (u + k) ^ 2 < p ∧ p < (u + k + 1) ^ 2
  | _, [], _, _, hk => by simp at hk
  | u, dp :: _, h, 0, _ => by
    simp only [checkFrom, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with ⟨⟨⟨⟨hpos, hlt⟩, hbound⟩, hprime⟩, _⟩
    simp only [Nat.add_zero]
    exact ⟨u ^ 2 + dp, isPrimeFast_spec _ hbound hprime, by omega, hlt⟩
  | u, _ :: rest, h, k + 1, hk => by
    simp only [checkFrom, Bool.and_eq_true] at h
    have hrec := checkFrom_spec (u + 1) rest h.2 k (by simp at hk; omega)
    have hadd : u + 1 + k = u + (k + 1) := by omega
    rwa [hadd] at hrec

private def w1 : List ℕ :=
  [16, 25, 2, 3, 22, 1, 4, 9, 2, 37, 10, 23, 4, 1, 8, 3, 4, 17, 10, 7,
   2, 3, 18, 11, 24, 1, 8, 15, 6, 7, 6, 9, 10, 21, 12, 5, 22, 15, 20, 1,
   12, 5, 10, 7, 2, 7, 4, 19, 42, 1]

private def w2 : List ℕ :=
  [2, 7, 24, 13, 6, 3, 4, 9, 22, 7, 16, 15, 2, 3, 16, 7, 10, 3, 2, 43,
   12, 5, 4, 7, 2, 21, 22, 13, 10, 7, 16, 7, 12, 1, 4, 1, 2, 7, 16, 11,
   16, 25, 10, 15, 16, 1, 18, 3, 8, 1]

private def w3 : List ℕ :=
  [6, 7, 4, 7, 14, 1, 4, 7, 28, 9, 16, 7, 10, 5, 18, 3, 2, 13, 12, 1,
   16, 7, 2, 3, 4, 23, 4, 7, 2, 1, 6, 5, 18, 3, 4, 1, 10, 17, 16, 1,
   2, 25, 22, 1, 6, 13, 2, 9, 10, 19]

private theorem w1_ok : checkFrom 301 w1 = true := by decide +kernel
private theorem w2_ok : checkFrom 351 w2 = true := by decide +kernel
private theorem w3_ok : checkFrom 401 w3 = true := by decide +kernel

private theorem w1_len : w1.length = 50 := by decide
private theorem w2_len : w2.length = 50 := by decide
private theorem w3_len : w3.length = 50 := by decide

end OeisA237720H1Proof

theorem OMA.solution :
    OMA.R_OeisA237720_conjecture_1_R2_H2_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi _
  by_cases h1 : u ≤ 350
  · have h := OeisA237720H1Proof.checkFrom_spec 301 OeisA237720H1Proof.w1
      OeisA237720H1Proof.w1_ok (u - 301) (by rw [OeisA237720H1Proof.w1_len]; omega)
    have hu : 301 + (u - 301) = u := by omega
    rwa [hu] at h
  · by_cases h2 : u ≤ 400
    · have h := OeisA237720H1Proof.checkFrom_spec 351 OeisA237720H1Proof.w2
        OeisA237720H1Proof.w2_ok (u - 351) (by rw [OeisA237720H1Proof.w2_len]; omega)
      have hu : 351 + (u - 351) = u := by omega
      rwa [hu] at h
    · have h := OeisA237720H1Proof.checkFrom_spec 401 OeisA237720H1Proof.w3
        OeisA237720H1Proof.w3_ok (u - 401) (by rw [OeisA237720H1Proof.w3_len]; omega)
      have hu : 401 + (u - 401) = u := by omega
      rwa [hu] at h
