import OMAReductions.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1
import Mathlib

namespace OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1

private def witnesses : Array ℕ :=
  #[7, 13, 31, 7, 7, 19, 7, 13, 13, 7,
    7, 7, 13, 7, 7, 7, 7, 13, 13, 37,
    37, 7, 13, 7, 7, 19, 13, 43, 7, 7,
    19, 7, 19, 13, 7, 19, 7, 19, 13, 13,
    37, 13, 13, 7, 7, 19, 7, 19, 7, 19]

private def noDivBelow (n : ℕ) : ℕ → Bool
  | 0 | 1 | 2 => true
  | d + 1 => (decide (n ≤ d) || decide (n % d ≠ 0)) && noDivBelow n d

private theorem noDivBelow_sound {n m : ℕ} (h : noDivBelow n m = true) :
    ∀ d, 2 ≤ d → d < m → d < n → n % d ≠ 0 := by
  induction m with
  | zero => intro _ _ hd; omega
  | succ m ih =>
    match m with
    | 0 => intro _ _ hd; omega
    | 1 => intro _ _ hd; omega
    | m' + 2 =>
      simp only [noDivBelow, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
      intro d hd2 hdm hdn
      by_cases hdeq : d = m' + 2
      · subst hdeq
        rcases h.1 with hle | hmod
        · omega
        · exact hmod
      · exact ih h.2 d hd2 (by omega) hdn

private def isPrimeLt1024 (n : ℕ) : Bool :=
  decide (2 ≤ n) && decide (n < 1024) && noDivBelow n 32

private theorem prime_of_isPrimeLt1024 {n : ℕ} (h : isPrimeLt1024 n = true) : n.Prime := by
  simp only [isPrimeLt1024, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨h2, hlt⟩, hnd⟩
  by_contra hnp
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hmf2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  have hmf32 : n.minFac < 32 := by nlinarith
  have hmfn : n.minFac < n := by nlinarith
  have hdvd : n.minFac ∣ n := Nat.minFac_dvd n
  have hmod : n % n.minFac = 0 := Nat.mod_eq_zero_of_dvd hdvd
  exact noDivBelow_sound hnd n.minFac hmf2 hmf32 hmfn hmod

private def checkOne (i : ℕ) : Bool :=
  let k := 159 + 6 * i
  let q := witnesses.getD i 0
  decide (q ≤ 2 * k) &&
  isPrimeLt1024 q &&
  isPrimeLt1024 (2 * k - q) &&
  decide (q % 6 = 1) &&
  decide ((2 * k - q) % 6 = 5)

private def checkAll : ℕ → Bool
  | 0 => true
  | i + 1 => checkOne i && checkAll i

private theorem checkAll_sound {m : ℕ} (h : checkAll m = true) :
    ∀ i, i < m → checkOne i = true := by
  induction m with
  | zero => intro _ hi; omega
  | succ m ih =>
    simp only [checkAll, Bool.and_eq_true] at h
    intro i hi
    by_cases heq : i = m
    · subst heq; exact h.1
    · exact ih h.2 i (by omega)

private theorem checkAll_50 : checkAll 50 = true := by decide +kernel

end OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a083339_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro k hk1 hk2 hk3
  set i := (k - 159) / 6
  have hi : i < 50 := by omega
  have hk_eq : 159 + 6 * i = k := by omega
  have hchk := OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1.checkAll_sound
    OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1.checkAll_50 i hi
  simp only [OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1.checkOne,
    Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨hle, hqp⟩, hrp⟩, hq6⟩, hr6⟩
  refine ⟨_, _, OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1.prime_of_isPrimeLt1024 hqp,
    OMA.Proof_oeis_a083339_R1_H2_R1_H1_R1_H2_R1_H1.prime_of_isPrimeLt1024 hrp, hq6, hr6, ?_⟩
  omega
