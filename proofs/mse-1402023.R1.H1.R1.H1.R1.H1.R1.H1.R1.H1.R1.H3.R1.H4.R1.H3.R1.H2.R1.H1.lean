import OMAReductions.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
import Mathlib

namespace OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1

private def powMod (m b : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e + 1 =>
    let n := e + 1
    have : n / 2 < n := Nat.div_lt_self (Nat.succ_pos e) (by decide)
    let h := powMod m b (n / 2)
    if n % 2 = 0 then h * h % m else h * h % m * b % m
termination_by e => e

private theorem powMod_eq (m b : ℕ) : ∀ e : ℕ, powMod m b e = b ^ e % m := by
  intro e
  induction e using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [powMod]
    | succ e =>
      have hlt : (e + 1) / 2 < e + 1 := Nat.div_lt_self (Nat.succ_pos e) (by decide)
      rw [powMod]
      simp only [ih ((e + 1) / 2) hlt]
      split_ifs with hev
      · have h2 : 2 * ((e + 1) / 2) = e + 1 := by omega
        rw [← Nat.mul_mod, ← pow_add, ← two_mul, h2]
      · have h2 : 2 * ((e + 1) / 2) + 1 = e + 1 := by omega
        rw [← Nat.mul_mod, Nat.mod_mul_mod, ← pow_add, ← two_mul, ← pow_succ, h2]

private theorem powMod_eq_one_of_zmod {p a e : ℕ} (hp : 1 < p)
    (h : (a : ZMod p) ^ e = 1) : powMod p a e = 1 := by
  rw [powMod_eq]
  have h1 : ((a ^ e : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h
  have h2 := (ZMod.natCast_eq_natCast_iff' (a ^ e) 1 p).mp h1
  simpa [Nat.mod_eq_of_lt hp] using h2

private theorem not_prime_of_fermat3 {p : ℕ} (hp3 : 3 < p)
    (h : powMod p 3 (p - 1) ≠ 1) : ¬ p.Prime := by
  intro hp
  have : Fact p.Prime := ⟨hp⟩
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h0
    have h0' : ((3 : ℕ) : ZMod p) = 0 := by simpa using h0
    rw [ZMod.natCast_eq_zero_iff] at h0'
    have := Nat.le_of_dvd (by decide) h0'
    omega
  exact h (powMod_eq_one_of_zmod hp.one_lt (ZMod.pow_card_sub_one_eq_one h3))

private theorem m1277_fermat : powMod (2 ^ 1277 - 1) 3 (2 ^ 1277 - 1 - 1) ≠ 1 := by
  decide +kernel

theorem h1_proof :
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro t h1 h2 hodd _ hmp
  have ht : t = 1277 := by
    rcases hodd with ⟨k, hk⟩
    omega
  subst ht
  have hgt : 3 < 2 ^ 1277 - 1 := by decide +kernel
  exact (not_prime_of_fermat3 hgt m1277_fermat hmp).elim

end OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 :=
  OMA.P_mse_1402023_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1_H1.h1_proof
