import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1

/-! Proof of step `Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1.H1`. -/

-- Step Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1.H1: hypothesis H1 of reduction Erdos366.erdos_366.variants.weaker.R2.H1.R2.H2.R1
-- Credit: @emirhanbakir

theorem OMA.solution : OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R2_H2_R1.H1 := by
  intro A B U V
  dsimp only
  intro h
  set a : ℤ := (A : ℤ)
  set b : ℤ := (B : ℤ)
  set u : ℤ := (U : ℤ)
  set v : ℤ := (V : ℤ)
  set x₀ : ℤ := b ^ 2 * v ^ 6 + a ^ 2 * u ^ 6 + 7 * a * b * u ^ 3 * v ^ 3
  set x₁ : ℤ := 3 * u * v ^ 2 * (b * v ^ 3 + 2 * a * u ^ 3)
  set x₂ : ℤ := 3 * u ^ 2 * v * (2 * b * v ^ 3 + a * u ^ 3)
  set δ : ℤ := b * v ^ 3 - a * u ^ 3
  have hz : x₀ ^ 2 = a * b * x₁ * x₂ + 1 := by dsimp only [x₀, x₁, x₂, a, b, u, v]; exact_mod_cast h
  have hid4 : x₀ ^ 2 - a * b * x₁ * x₂ = δ ^ 4 := by dsimp [x₀, x₁, x₂, δ]; ring
  have hid6 : x₀ ^ 3 + a * b ^ 2 * x₁ ^ 3 + a ^ 2 * b * x₂ ^ 3 - 3 * a * b * x₀ * x₁ * x₂ = δ ^ 6 := by
    dsimp [x₀, x₁, x₂, δ]; ring
  have hδ4 : δ ^ 4 = 1 := by linarith
  have hfac : (δ ^ 2 - 1) * (δ ^ 2 + 1) = 0 := by
    rw [show (δ ^ 2 - 1) * (δ ^ 2 + 1) = δ ^ 4 - 1 by ring, hδ4, sub_self]
  have hδ2 : δ ^ 2 = 1 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · linarith
    · nlinarith [sq_nonneg δ]
  have hδ6 : δ ^ 6 = 1 := by
    calc δ ^ 6 = (δ ^ 2) ^ 3 := by ring
      _ = 1 := by rw [hδ2]; ring
  have hgoal : x₀ ^ 3 + a * b ^ 2 * x₁ ^ 3 + a ^ 2 * b * x₂ ^ 3 = 3 * a * b * x₀ * x₁ * x₂ + 1 := by
    linarith
  dsimp only [x₀, x₁, x₂, a, b, u, v] at hgoal
  exact_mod_cast hgoal
