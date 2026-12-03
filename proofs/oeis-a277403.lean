import OMAStatements.S_oeis_a277403

open PowerSeries

namespace OMA.S_oeis_a277403_proof

private def Hurwitz (d : ℤ) (N : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ n ≤ N, ∃ z : ℤ, coeff n F * n.factorial = d * z

private lemma Hurwitz.add {d N F G} (hF : Hurwitz d N F) (hG : Hurwitz d N G) :
    Hurwitz d N (F + G) := fun n hn => by
  obtain ⟨x, hx⟩ := hF n hn; obtain ⟨y, hy⟩ := hG n hn
  exact ⟨x + y, by rw [map_add, add_mul, hx, hy]; push_cast; ring⟩

private lemma Hurwitz.sub {d N F G} (hF : Hurwitz d N F) (hG : Hurwitz d N G) :
    Hurwitz d N (F - G) := fun n hn => by
  obtain ⟨x, hx⟩ := hF n hn; obtain ⟨y, hy⟩ := hG n hn
  exact ⟨x - y, by rw [map_sub, sub_mul, hx, hy]; push_cast; ring⟩

private lemma Hurwitz.C_mul {d N F} (k : ℤ) (hF : Hurwitz d N F) :
    Hurwitz d N (C (k : ℚ) * F) := fun n hn => by
  obtain ⟨x, hx⟩ := hF n hn
  exact ⟨k * x, by rw [coeff_C_mul]; push_cast; linear_combination (k : ℚ) * hx⟩

private lemma Hurwitz.mono_d {d N F} (hF : Hurwitz d N F) : Hurwitz 1 N F := fun n hn => by
  obtain ⟨x, hx⟩ := hF n hn
  exact ⟨d * x, by push_cast; linear_combination hx⟩

private lemma Hurwitz.mul {d N F G} (hF : Hurwitz d N F) (hG : Hurwitz 1 N G) :
    Hurwitz d N (F * G) := fun n hn => by
  choose f hf using fun j : Fin (n + 1) => hF j.1 (by omega)
  choose g hg using fun j : Fin (n + 1) => hG (n - j.1) (by omega)
  refine ⟨∑ j : Fin (n + 1), (n.choose j.1 : ℤ) * f j * g j, ?_⟩
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i F * coeff j G),
    ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
  push_cast [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hch : (n.factorial : ℚ) =
      (n.choose j.1 : ℚ) * j.1.factorial * (n - j.1).factorial := by
    exact_mod_cast (Nat.choose_mul_factorial_mul_factorial (by omega : j.1 ≤ n)).symm
  calc coeff j.1 F * coeff (n - j.1) G * n.factorial
      = (n.choose j.1 : ℚ) * (coeff j.1 F * j.1.factorial) *
          (coeff (n - j.1) G * (n - j.1).factorial) := by rw [hch]; ring
    _ = (n.choose j.1 : ℚ) * (d * f j) * (1 * g j) := by rw [hf j, hg j]; norm_num
    _ = d * ((n.choose j.1 : ℚ) * f j * g j) := by ring

private lemma Hurwitz.deriv {d N F} (hF : Hurwitz d (N + 1) F) :
    Hurwitz d N (derivative ℚ F) := fun n hn => by
  obtain ⟨z, hz⟩ := hF (n + 1) (by omega)
  exact ⟨z, by rw [coeff_derivative, Nat.factorial_succ] at *; push_cast at *; linear_combination hz⟩

private lemma Hurwitz.of_deriv {d N F} (h0 : coeff 0 F = 0)
    (hF : Hurwitz d N (derivative ℚ F)) : Hurwitz d (N + 1) F := fun n hn => by
  cases n with
  | zero => exact ⟨0, by simp [h0]⟩
  | succ m =>
    obtain ⟨z, hz⟩ := hF m (by omega)
    rw [coeff_derivative] at hz
    exact ⟨z, by rw [Nat.factorial_succ]; push_cast; linear_combination hz⟩

private lemma Hurwitz.divpow {G : PowerSeries ℚ} (h0 : coeff 0 G = 0)
    (hG : ∀ N, Hurwitz 1 N G) :
    ∀ k N, Hurwitz 1 N (C ((k.factorial : ℚ)⁻¹) * G ^ k) := by
  intro k; induction k with
  | zero =>
    intro N n _
    cases n with
    | zero => exact ⟨1, by simp⟩
    | succ m => exact ⟨0, by simp [coeff_one]⟩
  | succ k ih =>
    intro N
    have hder : derivative ℚ (C (((k + 1).factorial : ℚ)⁻¹) * G ^ (k + 1)) =
        derivative ℚ G * (C ((k.factorial : ℚ)⁻¹) * G ^ k) := by
      rw [Derivation.leibniz, derivative_C, smul_zero, add_zero, Derivation.leibniz_pow]
      simp only [Nat.add_sub_cancel, nsmul_eq_mul, smul_eq_mul]
      rw [show ((k + 1 : ℕ) : PowerSeries ℚ) = C ((k + 1 : ℕ) : ℚ) by ext m; simp]
      have hfac : C (((k + 1).factorial : ℚ)⁻¹) * C ((k + 1 : ℕ) : ℚ) = C ((k.factorial : ℚ)⁻¹) := by
        rw [← map_mul]; congr 1; rw [Nat.factorial_succ]; push_cast
        have : (k : ℚ) + 1 ≠ 0 := by positivity
        have : (k.factorial : ℚ) ≠ 0 := by positivity
        field_simp
      linear_combination G ^ k * derivative ℚ G * hfac
    have h0' : coeff 0 (C (((k + 1).factorial : ℚ)⁻¹) * G ^ (k + 1)) = 0 := by
      rw [coeff_C_mul, coeff_zero_eq_constantCoeff, map_pow, ← coeff_zero_eq_constantCoeff, h0,
        zero_pow (Nat.succ_ne_zero k), mul_zero]
    exact fun n hn =>
      Hurwitz.of_deriv h0' (by rw [hder]; exact (hG (N + 1)).deriv.mul (ih N)) n (by omega)

private lemma coeff_pow_zero_of_lt {G : PowerSeries ℚ} (h0 : coeff 0 G = 0) :
    ∀ k n, n < k → coeff n (G ^ k) = 0 := by
  intro k; induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (G ^ k) * coeff j G)]
    refine Finset.sum_eq_zero fun j hj => ?_
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjn : j = n
    · rw [hjn, Nat.sub_self, h0, mul_zero]
    · rw [ih j (by omega), zero_mul]

private lemma coeff_pow_self {G : PowerSeries ℚ} (h0 : coeff 0 G = 0) (h1 : coeff 1 G = 1) :
    ∀ k, coeff k (G ^ k) = 1 := by
  intro k; induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => coeff i (G ^ k) * coeff j G),
      Finset.sum_eq_single k]
    · simp [ih, h1]
    · intro j hj hjk
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hlt : j < k
      · rw [coeff_pow_zero_of_lt h0 k j hlt, zero_mul]
      · rw [show k + 1 - j = 0 by omega, h0, mul_zero]
    · intro hk; exact absurd (Finset.mem_range.mpr (by omega)) hk

private lemma coeff_subst_eq_sum {G F : PowerSeries ℚ} (h0 : coeff 0 G = 0) (n : ℕ) :
    coeff n (subst G F) = ∑ k ∈ Finset.range (n + 1), coeff k F * coeff n (G ^ k) := by
  have hs : HasSubst G :=
    HasSubst.of_constantCoeff_zero (by change constantCoeff G = 0; rw [← coeff_zero_eq_constantCoeff]; exact h0)
  rw [coeff_subst' hs, finsum_eq_sum_of_support_subset _ (s := Finset.range (n + 1))]
  · exact Finset.sum_congr rfl fun _ _ => smul_eq_mul _ _
  · intro k hk; by_contra hnot
    simp only [Finset.mem_coe, Finset.mem_range, not_lt] at hnot
    exact hk (by dsimp; rw [coeff_pow_zero_of_lt h0 k n (by omega), mul_zero])

end OMA.S_oeis_a277403_proof

open OMA.S_oeis_a277403_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a277403.main := by
  intro a A I hA ha0 hI0 hId heq
  have hI0' : coeff 0 I = 0 := by rwa [coeff_zero_eq_constantCoeff]
  have hG0 : coeff 0 (X - I) = 0 := by simp [hI0]
  have hI1 : coeff 1 I = 0 := by
    have h := congr_arg (coeff 0) hId
    rw [coeff_derivative, hA, coeff_mk, ha0] at h; simpa using h
  have hG1 : coeff 1 (X - I) = 1 := by simp [hI1]
  have ha1 : a 1 = 1 := by
    have h := congr_arg (coeff 1) heq
    rw [coeff_subst_eq_sum hG0 1, Finset.sum_range_succ, Finset.sum_range_one,
      hA, coeff_mk, coeff_mk, ha0, map_add, coeff_X, hI1] at h
    simp [hG1] at h; exact_mod_cast h
  have hI2 : coeff 2 I = 1 / 2 := by
    have h := congr_arg (coeff 1) hId
    rw [coeff_derivative, hA, coeff_mk, ha1] at h; norm_num at h; linarith
  have ha2 : a 2 = 2 := by
    have h := congr_arg (coeff 2) heq
    rw [coeff_subst_eq_sum hG0 2, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hA, coeff_mk, coeff_mk, coeff_mk, ha0, ha1, map_add, coeff_X, hI2,
      coeff_pow_self hG0 hG1 2] at h
    have hG2 : coeff 2 (X - I) = -(1 / 2) := by simp [coeff_X, hI2]
    rw [pow_one, hG2] at h; norm_num at h; exact_mod_cast (by linarith : (a 2 : ℚ) = 2)
  have hAH : ∀ N, Hurwitz 1 N A := fun N n _ =>
    ⟨a n, by rw [hA, coeff_mk, div_mul_cancel₀ _ (by positivity)]; simp⟩
  have hIH : ∀ N, Hurwitz 1 N I := fun N n hn =>
    Hurwitz.of_deriv hI0' (by rw [hId]; exact hAH N) n (by omega)
  have hGH : ∀ N, Hurwitz 1 N (X - I) := fun N =>
    Hurwitz.sub (show Hurwitz 1 N X from fun n _ => by
      rcases n with _ | _ | k <;> [exact ⟨0, by simp⟩; exact ⟨1, by simp⟩; exact ⟨0, by simp [coeff_X]⟩]) (hIH N)
  let A0 : PowerSeries ℚ := X + X ^ 2
  let I0 : PowerSeries ℚ := C (1 / 2) * X ^ 2 + C (1 / 3) * X ^ 3
  let G0 : PowerSeries ℚ := X - I0
  let B : PowerSeries ℚ := A - A0
  let J : PowerSeries ℚ := I - I0
  have hI0d : derivative ℚ I0 = A0 := by
    ext n; rw [coeff_derivative]; simp only [I0, A0, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
    match n with
    | 0 => simp
    | 1 | 2 => norm_num
    | k + 3 => simp [show k + 3 ≠ 1 by omega, show k + 3 ≠ 2 by omega]
  have hG0H : ∀ N, Hurwitz 1 N G0 := fun N n _ => by
    simp only [G0, I0, map_sub, map_add, coeff_C_mul, coeff_X, coeff_X_pow]
    match n with
    | 0 => exact ⟨0, by simp⟩
    | 1 => exact ⟨1, by simp⟩
    | 2 => exact ⟨-1, by norm_num⟩
    | 3 => exact ⟨-2, by norm_num⟩
    | k + 4 => exact ⟨0, by simp [show k + 4 ≠ 1 by omega, show k + 4 ≠ 2 by omega, show k + 4 ≠ 3 by omega]⟩
  have hEH : ∀ N, Hurwitz 10 N (G0 + G0 ^ 2 - (X + I0)) := by
    have hI06 : C (6 : ℚ) * I0 = 3 * X ^ 2 + 2 * X ^ 3 := by
      dsimp only [I0]; rw [mul_add, ← mul_assoc, ← mul_assoc, ← map_mul, ← map_mul]
      norm_num; simp only [map_ofNat]
    have hG06 : C (6 : ℚ) * G0 = 6 * X - 3 * X ^ 2 - 2 * X ^ 3 := by
      dsimp only [G0]; rw [mul_sub, hI06]; simp only [map_ofNat]; ring
    have hE36 : C (36 : ℚ) * (G0 + G0 ^ 2 - (X + I0)) =
        -(C 60 * X ^ 3) - C 15 * X ^ 4 + C 12 * X ^ 5 + C 4 * X ^ 6 := by
      have h36 : C (36 : ℚ) = C 6 * C 6 := by rw [← map_mul]; norm_num
      calc C (36 : ℚ) * (G0 + G0 ^ 2 - (X + I0))
          = C 6 * (C 6 * G0) + (C 6 * G0) ^ 2 - C 6 * (C 6 * X + C 6 * I0) := by rw [h36]; ring
        _ = _ := by rw [hG06, hI06]; simp only [map_ofNat]; ring
    intro N n _
    have hc := congr_arg (coeff n) hE36
    rw [coeff_C_mul] at hc
    conv_rhs at hc => simp only [map_add, map_sub, map_neg, coeff_C_mul, coeff_X_pow]
    match n with
    | 0 | 1 | 2 => exact ⟨0, by norm_num at hc ⊢; linarith⟩
    | 3 => exact ⟨-1, by norm_num at hc ⊢; linarith⟩
    | 4 => exact ⟨-1, by norm_num at hc ⊢; linarith⟩
    | 5 => exact ⟨4, by norm_num at hc ⊢; linarith⟩
    | 6 => exact ⟨8, by norm_num at hc ⊢; linarith⟩
    | k + 7 =>
      have h0 : coeff (k + 7) (G0 + G0 ^ 2 - (X + I0)) = 0 := by
        simp [show k + 7 ≠ 3 by omega, show k + 7 ≠ 4 by omega,
          show k + 7 ≠ 5 by omega, show k + 7 ≠ 6 by omega] at hc
        exact hc
      exact ⟨0, by rw [h0]; simp⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hBH : Hurwitz 10 (n - 1) B := fun k hk => by
      simp only [B, A0, map_sub, map_add, hA, coeff_mk, coeff_X, coeff_X_pow]
      match k with
      | 0 => exact ⟨0, by simp [ha0]⟩
      | 1 => exact ⟨0, by simp [ha1]⟩
      | 2 => exact ⟨0, by norm_num [ha2]⟩
      | m + 3 =>
        obtain ⟨z, hz⟩ := ih (m + 3) (by omega) (by omega)
        refine ⟨z, ?_⟩
        rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero,
          div_mul_cancel₀ _ (by positivity), hz]; push_cast; ring
    have hJH : Hurwitz 10 n J := fun k hk => by
      have hJ0 : coeff 0 J = 0 := by simp [J, I0, hI0]
      exact Hurwitz.of_deriv hJ0 (by rw [show derivative ℚ J = B by simp [J, B, hId, hI0d]]; exact hBH) k (by omega)
    have hhs : HasSubst (X - I) :=
      HasSubst.of_constantCoeff_zero (by change constantCoeff (X - I) = 0; rw [← coeff_zero_eq_constantCoeff]; exact hG0)
    have hdecomp : ((G0 + G0 ^ 2 - (X + I0)) - C 2 * J - C 2 * (J * G0) + J * J) + subst (X - I) B = 0 := by
      have hsubA : subst (X - I) A = subst (X - I) A0 + subst (X - I) B := by
        rw [show A = A0 + B by simp [B], subst_add hhs]
      have hsubA0 : subst (X - I) A0 = (X - I) + (X - I) ^ 2 := by
        simp [A0, subst_add hhs, subst_pow hhs, subst_X hhs]
      have hGI : X - I = G0 - J := by simp [G0, J]
      have hXI : X + I = X + I0 + J := by simp [J]
      rw [map_ofNat]
      calc (G0 + G0 ^ 2 - (X + I0)) - 2 * J - 2 * (J * G0) + J * J + subst (X - I) B
          = subst (X - I) A - (X + I) := by rw [hsubA, hsubA0, hGI, hXI]; ring
        _ = 0 := by rw [heq, sub_self]
    obtain ⟨r, hr⟩ := (((hEH n).sub (hJH.C_mul 2)).sub ((hJH.mul (hG0H n)).C_mul 2)).add
      (hJH.mul hJH.mono_d) n le_rfl
    simp only [Int.cast_ofNat] at hr
    choose zb hzb using fun k : Fin n => hBH k.1 (by omega)
    choose wg hwg using fun k : Fin n => Hurwitz.divpow hG0 hGH k.1 n n le_rfl
    have hsubB : coeff n (subst (X - I) B) * n.factorial =
        a n + 10 * ((∑ k : Fin n, zb k * wg k : ℤ) : ℚ) := by
      rw [coeff_subst_eq_sum hG0 n, Finset.sum_range_succ, coeff_pow_self hG0 hG1 n, mul_one,
        add_mul, ← Fin.sum_univ_eq_sum_range, Finset.sum_mul]
      have hBn : coeff n B * n.factorial = a n := by
        simp only [B, A0, map_sub, map_add, hA, coeff_mk, coeff_X, coeff_X_pow]
        rw [if_neg (by omega), if_neg (by omega), add_zero, sub_zero, div_mul_cancel₀ _ (by positivity)]
      have hsum : ∑ k : Fin n, coeff k.1 B * coeff n ((X - I) ^ k.1) * n.factorial =
          ∑ k : Fin n, (10 : ℚ) * (zb k * wg k) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have h1 := hzb k; have h2 := hwg k; rw [coeff_C_mul] at h2
        have hfk : (k.1.factorial : ℚ) ≠ 0 := by positivity
        calc coeff k.1 B * coeff n ((X - I) ^ k.1) * n.factorial
            = (coeff k.1 B * k.1.factorial) * ((k.1.factorial : ℚ)⁻¹ * coeff n ((X - I) ^ k.1) * n.factorial) := by
                field_simp
          _ = (10 * (zb k : ℚ)) * (1 * (wg k : ℚ)) := by rw [h1, h2]; norm_num
          _ = 10 * (zb k * wg k) := by ring
      rw [hBn, hsum, ← Finset.mul_sum]; push_cast; ring
    have h0c := congr_arg (fun F => coeff n F * (n.factorial : ℚ)) hdecomp
    rw [map_add, add_mul, map_zero, zero_mul, hr, hsubB] at h0c
    have hz : ((10 * r + (a n + 10 * ∑ k : Fin n, zb k * wg k) : ℤ) : ℚ) = 0 := by
      push_cast at h0c ⊢; linarith
    have hz' : 10 * r + (a n + 10 * ∑ k : Fin n, zb k * wg k) = 0 := by exact_mod_cast hz
    exact ⟨-(r + ∑ k : Fin n, zb k * wg k), by omega⟩
