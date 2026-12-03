import FormalConjectures.HilbertProblems.«17»

/-! The Motzkin polynomial is not a sum of squares in `ℝ[x, y]`. -/

open MvPolynomial

theorem OMA.solution : type_of% @Hilbert17.f_not_sum_of_squares := by
  classical
  rintro ⟨n, -, S, hS⟩
  have ext2 : ∀ {β γ : Fin 2 →₀ ℕ}, β 0 = γ 0 → β 1 = γ 1 → β = γ := fun h0 h1 => by
    ext i; fin_cases i <;> assumption
  have fc (ν : Fin 2 →₀ ℕ) : coeff ν Hilbert17.f =
      (if ν 0 = 4 ∧ ν 1 = 2 then (1 : ℝ) else 0) + (if ν 0 = 2 ∧ ν 1 = 4 then 1 else 0) -
      (if ν 0 = 2 ∧ ν 1 = 2 then 3 else 0) + (if ν 0 = 0 ∧ ν 1 = 0 then 1 else 0) := by
    have m (a b : ℕ) : (X 0 ^ a * X 1 ^ b : MvPolynomial (Fin 2) ℝ) =
        monomial (Finsupp.single 0 a + Finsupp.single 1 b) 1 := by
      rw [X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul, one_mul]
    have e (a b : ℕ) : Finsupp.single (0 : Fin 2) a + Finsupp.single 1 b = ν ↔ ν 0 = a ∧ ν 1 = b :=
      ⟨fun h => ⟨by simpa using congrArg (· 0) h.symm, by simpa using congrArg (· 1) h.symm⟩,
        fun ⟨h0, h1⟩ => ext2 (by simpa using h0.symm) (by simpa using h1.symm)⟩
    have e0 : (0 : Fin 2 →₀ ℕ) = ν ↔ ν 0 = 0 ∧ ν 1 = 0 :=
      ⟨fun h => ⟨by simp [← h], by simp [← h]⟩, fun ⟨h0, h1⟩ => ext2 (by simpa using h0.symm) (by simpa using h1.symm)⟩
    rw [Hilbert17.f, mul_assoc (3 : MvPolynomial (Fin 2) ℝ), m, m, m,
      show (3 : MvPolynomial (Fin 2) ℝ) = C 3 from (map_ofNat C 3).symm, C_mul_monomial, mul_one,
      coeff_add, coeff_sub, coeff_add, coeff_monomial, coeff_monomial, coeff_monomial, coeff_one]
    simp only [e, e0]
  have sqc (μ : Fin 2 →₀ ℕ)
      (h : ∀ i, ∀ β ∈ (S i).support, ∀ γ ∈ (S i).support, β + γ = μ + μ → β = μ) :
      coeff (μ + μ) Hilbert17.f = ∑ i, coeff μ (S i) ^ 2 := by
    rw [hS, coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pow_two, coeff_mul, pow_two]
    refine Finset.sum_eq_single (μ, μ) (fun ⟨β, γ⟩ hbg hne => ?_) (by simp)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hbg
    by_contra hp
    have hβ : β ∈ (S i).support := mem_support_iff.2 fun h0 => hp (by simp [h0])
    have hγ : γ ∈ (S i).support := mem_support_iff.2 fun h0 => hp (by simp [h0])
    exact hne (Prod.ext (h i β hβ γ hγ hbg) (add_left_cancel (h i β hβ γ hγ hbg ▸ hbg)))
  let U := Finset.univ.biUnion fun i => (S i).support
  have top (p q : ℤ) (hq : q ≠ 0) (i : Fin n) (β : Fin 2 →₀ ℕ) (hβ : β ∈ (S i).support) :
      ∃ a b : ℕ, ((a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 0)) ∧
        p * β 0 + q * β 1 ≤ p * a + q * b := by
    let l (x : Fin 2 →₀ ℕ) : ℤ := p * x 0 + q * x 1
    obtain ⟨μ, hμ, hmax⟩ := Finset.exists_max_image U (fun x => toLex (l x, x 0))
      ⟨β, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hβ⟩⟩
    have hle x (hx : x ∈ U) : l x ≤ l μ ∧ (l x = l μ → x 0 ≤ μ 0) := by
      have := hmax x hx; simp only [Prod.Lex.le_iff, ofLex_toLex] at this; omega
    have hpos : coeff (μ + μ) Hilbert17.f ≠ 0 := by
      rw [sqc μ fun j x hx y hy hxy => by
        have hx' := hle x (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hx⟩)
        have hy' := hle y (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hy⟩)
        have e0 := congrArg (· 0) hxy; have e1 := congrArg (· 1) hxy
        simp only [Finsupp.add_apply] at e0 e1
        have e0z : (x 0 : ℤ) + y 0 = μ 0 + μ 0 := by exact_mod_cast e0
        have e1z : (x 1 : ℤ) + y 1 = μ 1 + μ 1 := by exact_mod_cast e1
        have el : l x + l y = l μ + l μ := by dsimp [l]; linear_combination p * e0z + q * e1z
        have hlx : l x = l μ := by omega
        have h0 : x 0 = μ 0 := by omega
        have h1 : q * (x 1 : ℤ) = q * (μ 1 : ℤ) := by dsimp [l] at hlx; rw [h0] at hlx; linarith
        exact ext2 h0 (by exact_mod_cast mul_left_cancel₀ hq h1)]
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.1 hμ
      have := mem_support_iff.1 hj
      exact (Finset.sum_pos' (fun k _ => sq_nonneg _) ⟨j, Finset.mem_univ _, by positivity⟩).ne'
    refine ⟨μ 0, μ 1, ?_, (hle β (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, hβ⟩)).1⟩
    rw [fc] at hpos; by_contra hc; apply hpos
    have a0 : (μ + μ) 0 = μ 0 + μ 0 := rfl; have a1 : (μ + μ) 1 = μ 1 + μ 1 := rfl
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
    norm_num
  have key i β (hβ : β ∈ (S i).support) : β 0 + β 1 ≤ 3 ∧ β 0 ≤ 2 * β 1 ∧ β 1 ≤ 2 * β 0 :=
    ⟨by obtain ⟨a, b, hab, h⟩ := top 1 1 (by norm_num) i β hβ; omega,
     by obtain ⟨a, b, hab, h⟩ := top 1 (-2) (by norm_num) i β hβ; omega,
     by obtain ⟨a, b, hab, h⟩ := top (-2) 1 (by norm_num) i β hβ; omega⟩
  let e11 : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1
  have e11_0 : e11 0 = 1 := by simp [e11]
  have e11_1 : e11 1 = 1 := by simp [e11]
  have hc := sqc e11 fun i β hβ γ hγ h => by
    have := key i β hβ; have := key i γ hγ
    have e0 := congrArg (· 0) h; have e1 := congrArg (· 1) h
    simp only [Finsupp.add_apply, e11_0, e11_1] at e0 e1
    exact ext2 (by omega) (by omega)
  rw [fc] at hc
  have a0 : (e11 + e11) 0 = 2 := by simp [e11_0]
  have a1 : (e11 + e11) 1 = 2 := by simp [e11_1]
  rw [if_neg (by omega), if_neg (by omega), if_pos ⟨a0, a1⟩, if_neg (by omega)] at hc
  linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => sq_nonneg (coeff e11 (S i))]
