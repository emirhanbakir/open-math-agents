import OMAReductions.R_oeis_a309358_R1

-- Step oeis-a309358.R1.H2: hypothesis H2 of reduction oeis-a309358.R1
-- Credit: @emirhanbakir
-- H2 := ∀ t : ℕ, 2 ≤ t → t < 10 → ¬ (10 ^ 2 ^ t + 1).Prime

namespace OMA.P_oeis_a309358_R1_H2

private def sqMod : ℕ → ℕ → ℕ → ℕ
  | 0, x, m => x % m
  | t + 1, x, m => sqMod t (x * x % m) m

private lemma sqMod_eq : ∀ (t x m : ℕ), sqMod t x m = x ^ (2 ^ t) % m
  | 0, x, m => by simp [sqMod]
  | t + 1, x, m => by
    simp only [sqMod]
    rw [sqMod_eq t (x * x % m) m]
    have h1 : (x * x % m) ^ (2 ^ t) ≡ (x * x) ^ (2 ^ t) [MOD m] :=
      (Nat.mod_modEq (x * x) m).pow (2 ^ t)
    have h2 : (x * x) ^ (2 ^ t) = x ^ (2 ^ (t + 1)) := by
      rw [← sq, ← pow_mul, pow_succ']
    rw [h2] at h1
    exact h1

private lemma not_prime_of_factor {t p : ℕ} (hp1 : 1 < p) (hplt : p < 10 ^ 2 ^ t + 1)
    (hsq : sqMod t 10 p = p - 1) : ¬ (10 ^ 2 ^ t + 1).Prime := by
  have hmod : 10 ^ 2 ^ t % p = p - 1 := by
    rw [← sqMod_eq t 10 p]
    exact hsq
  have hdvd : p ∣ 10 ^ 2 ^ t + 1 := by
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod, hmod]
    have h1 : p - 1 + 1 % p = p := by
      rw [Nat.mod_eq_of_lt hp1]
      omega
    rw [h1, Nat.mod_self]
  exact Nat.not_prime_of_dvd_of_lt hdvd hp1 hplt

private lemma lt_ten_pow_two_pow {t p : ℕ} (ht : 4 ≤ t) (hp : p < 10 ^ 10) :
    p < 10 ^ 2 ^ t + 1 := by
  have h1 : 10 ≤ 2 ^ t := by
    calc 10 ≤ 2 ^ 4 := by decide
      _ ≤ 2 ^ t := Nat.pow_le_pow_right (by omega) ht
  have h2 : 10 ^ 10 ≤ 10 ^ 2 ^ t := Nat.pow_le_pow_right (by omega) h1
  omega

end OMA.P_oeis_a309358_R1_H2

theorem OMA.solution : OMA.R_oeis_a309358_R1.H2 := by
  intro t ht2 ht10
  interval_cases t
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 73) (by decide) (by norm_num) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 17) (by decide) (by norm_num) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 353) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 19841) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 1265011073) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 257) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 10753) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
  · exact OMA.P_oeis_a309358_R1_H2.not_prime_of_factor (p := 1514497) (by decide)
      (OMA.P_oeis_a309358_R1_H2.lt_ten_pow_two_pow (by omega) (by norm_num)) (by decide)
