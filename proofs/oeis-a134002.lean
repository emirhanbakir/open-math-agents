import OMAStatements.S_oeis_a134002
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

theorem OMA.solution : type_of% @OMA.S_oeis_a134002.main := by
  intro n hn hno
  by_contra hnp
  by_cases h5 : 5 ∣ n
  · obtain ⟨k, rfl⟩ := h5
    rcases k with _ | m
    · omega
    refine hno ⟨4 * m + 2, 3 * m + 4, by omega, by omega, by ring⟩
  set N := n ^ 2 + (n + 5) ^ 2
  have hN_odd : N % 2 = 1 := by
    have : (n ^ 2 + (n + 5) ^ 2) % 2 = (n * n + (n + 5) * (n + 5)) % 2 := by ring_nf
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> dsimp [N] <;> ring_nf <;> omega
  have hN_gt : 1 < N := by dsimp [N]; nlinarith
  have h5N : ¬ 5 ∣ N := fun hd => h5 <| by
    have h1 : 5 ∣ 2 * n ^ 2 := by
      have : N = 2 * n ^ 2 + 5 * (2 * n + 5) := by dsimp [N]; ring
      rw [this] at hd
      exact (Nat.dvd_add_left ⟨2 * n + 5, rfl⟩).1 hd
    exact Nat.prime_five.dvd_of_dvd_pow ((Nat.prime_five.dvd_mul.1 h1).resolve_left (by decide))
  have rep_of_ne : ∀ A B : ℕ, A ≤ B → A ≠ 5 → A ^ 2 + B ^ 2 = 2 * N → False := fun A B hAB hA5 hEq => by
    have hpar : A % 2 = 1 ∧ B % 2 = 1 := by
      have h4 : (A ^ 2 + B ^ 2) % 4 = 2 := by rw [hEq]; omega
      have ha : A % 2 = 0 ∨ A % 2 = 1 := by omega
      have hb : B % 2 = 0 ∨ B % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exfalso
        have : A = 2 * (A / 2) := by omega
        have : B = 2 * (B / 2) := by omega
        have : (A ^ 2 + B ^ 2) % 4 = 0 := by
          rw [‹A = 2 * (A / 2)›, ‹B = 2 * (B / 2)›]; ring_nf; omega
        omega
      · exfalso; have := congrArg (· % 2) hEq; simp [Nat.add_mod, Nat.pow_mod, ha, hb] at this
      · exfalso; have := congrArg (· % 2) hEq; simp [Nat.add_mod, Nat.pow_mod, ha, hb] at this
      · exact ⟨ha, hb⟩
    have hA7 : 7 ≤ A := by
      by_contra hlt
      have hA9 : A ^ 2 ≤ 9 := by
        have : A = 1 ∨ A = 3 := by omega
        rcases this with rfl | rfl <;> norm_num
      have h1 : (2 * n + 5) ^ 2 < B ^ 2 := by dsimp [N] at hEq; nlinarith
      have h2 : B ^ 2 < (2 * n + 7) ^ 2 := by dsimp [N] at hEq; nlinarith
      have h3 : 2 * n + 5 < B := by nlinarith
      have h4 : B < 2 * n + 7 := by nlinarith
      omega
    refine hno ⟨(A - 5) / 2, (B - 5) / 2, by omega, by omega, ?_⟩
    have hA' : 2 * ((A - 5) / 2) + 5 = A := by omega
    have hB' : 2 * ((B - 5) / 2) + 5 = B := by omega
    dsimp [N] at hEq
    nlinarith
  have sq_of_dvd : ∀ m, 0 < m → m ∣ N → ∃ a b : ℕ, a ^ 2 + b ^ 2 = m := fun m => by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro hm hmd
      by_cases hm1 : m = 1
      · subst hm1; exact ⟨1, 0, by norm_num⟩
      have hp : m.minFac.Prime := Nat.minFac_prime hm1
      have hpd : m.minFac ∣ m := Nat.minFac_dvd m
      have hpN : m.minFac ∣ N := hpd.trans hmd
      have : Fact m.minFac.Prime := ⟨hp⟩
      have hpn : ¬ m.minFac ∣ n := fun hd => by
        have h1 : m.minFac ∣ (n + 5) ^ 2 := (Nat.dvd_add_right (dvd_pow hd (by decide))).1 hpN
        have h2 : m.minFac ∣ n + 5 := hp.dvd_of_dvd_pow h1
        have h3 : m.minFac ∣ 5 := (Nat.dvd_add_right hd).1 h2
        have h4 : m.minFac = 5 := (Nat.prime_five.eq_one_or_self_of_dvd _ h3).resolve_left hp.ne_one
        exact h5 (h4 ▸ hd)
      have hp4 : m.minFac % 4 ≠ 3 := by
        rw [← ZMod.exists_sq_eq_neg_one_iff]
        refine ⟨((n : ZMod m.minFac)⁻¹ * (n + 5 : ZMod m.minFac)), ?_⟩
        have hz : ((n : ZMod m.minFac) ^ 2 + (n + 5 : ZMod m.minFac) ^ 2) = 0 := by
          have := (ZMod.natCast_eq_zero_iff N m.minFac).2 hpN
          simpa [N] using this
        have hne : (n : ZMod m.minFac) ≠ 0 := mt (ZMod.natCast_eq_zero_iff n m.minFac).1 hpn
        rw [← pow_two, mul_pow, inv_pow]
        have hinv : ((n : ZMod m.minFac) ^ 2)⁻¹ * (n : ZMod m.minFac) ^ 2 = 1 :=
          inv_mul_cancel₀ (pow_ne_zero 2 hne)
        have : (n + 5 : ZMod m.minFac) ^ 2 = -((n : ZMod m.minFac) ^ 2) := eq_neg_of_add_eq_zero_right hz
        rw [this, mul_neg, hinv]
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq hp4
      obtain ⟨c, d, hcd⟩ := ih (m / m.minFac) (Nat.div_lt_self hm hp.one_lt)
        (Nat.div_pos (Nat.le_of_dvd hm hpd) hp.pos) ((Nat.div_dvd_of_dvd hpd).trans hmd)
      refine ⟨Int.natAbs ((a : ℤ) * c - (b : ℤ) * d), a * d + b * c, ?_⟩
      have hmul : m.minFac * (m / m.minFac) = m := Nat.mul_div_cancel' hpd
      zify
      rw [sq_abs]
      have hab' : (a : ℤ) ^ 2 + b ^ 2 = m.minFac := by exact_mod_cast hab
      have hcd' : (c : ℤ) ^ 2 + d ^ 2 = m / m.minFac := by exact_mod_cast hcd
      have hmul' : (m.minFac : ℤ) * (m / m.minFac) = m := by exact_mod_cast hmul
      linear_combination (a ^ 2 + b ^ 2 : ℤ) * hcd' + (m / m.minFac : ℤ) * hab' + hmul'
  set u := N.minFac
  set v := N / u
  have hu_prime : u.Prime := Nat.minFac_prime (by omega)
  have hu_dvd : u ∣ N := Nat.minFac_dvd N
  have huv : u * v = N := Nat.mul_div_cancel' hu_dvd
  have hv_gt : 1 < v := by
    have : u < N := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hu_dvd) (fun h => hnp (h ▸ hu_prime))
    have : 0 < v := Nat.div_pos (Nat.le_of_dvd (by omega) hu_dvd) hu_prime.pos
    nlinarith
  have hu_odd : u % 2 = 1 := by
    by_contra h; have : 2 ∣ u := by omega
    have : 2 ∣ N := this.trans hu_dvd; omega
  have hv_odd : v % 2 = 1 := by
    by_contra h; have : 2 ∣ v := by omega
    have : 2 ∣ N := this.trans (Nat.div_dvd_of_dvd hu_dvd); omega
  obtain ⟨r, s, hrs⟩ := sq_of_dvd u hu_prime.pos hu_dvd
  obtain ⟨t, w, htw⟩ := sq_of_dvd v (by omega) (Nat.div_dvd_of_dvd hu_dvd)
  have hr_pos : 0 < r := by
    by_contra h; have hr0 : r = 0 := by omega
    subst hr0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hrs
    rcases hu_prime.eq_one_or_self_of_dvd s (by rw [← hrs]; exact dvd_pow_self s (by decide)) with h1 | hs <;>
      nlinarith [hu_prime.two_le]
  have hs_pos : 0 < s := by
    by_contra h; have hs0 : s = 0 := by omega
    subst hs0; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at hrs
    rcases hu_prime.eq_one_or_self_of_dvd r (by rw [← hrs]; exact dvd_pow_self r (by decide)) with h1 | hr <;>
      nlinarith [hu_prime.two_le]
  have hrs_ne : r ≠ s := fun h => by
    subst h; have hu2 : u = 2 * r ^ 2 := by linarith
    rw [hu2] at hu_odd; omega
  have htw_ne : t ≠ w := fun h => by
    subst h; have hv2 : v = 2 * t ^ 2 := by linarith
    rw [hv2] at hv_odd; omega
  by_cases htw0 : t = 0 ∨ w = 0
  · obtain ⟨k, hk⟩ : ∃ k : ℕ, 1 < k ∧ v = k ^ 2 := by
      rcases htw0 with rfl | rfl
      · exact ⟨w, by nlinarith, by linarith⟩
      · exact ⟨t, by nlinarith, by linarith⟩
    have hA : (Int.natAbs ((r * k : ℤ) - s * k)) ^ 2 + (r * k + s * k) ^ 2 = 2 * N := by
      zify; rw [sq_abs]
      have h1 : (r : ℤ) ^ 2 + s ^ 2 = u := by exact_mod_cast hrs
      have h2 : (v : ℤ) = k ^ 2 := by exact_mod_cast hk.2
      have h3 : (u : ℤ) * v = N := by exact_mod_cast huv
      rw [← h3, ← h1, h2]; ring
    have hle : Int.natAbs ((r * k : ℤ) - s * k) ≤ r * k + s * k := by
      zify; rw [abs_le]; constructor <;> nlinarith
    have hne5 : Int.natAbs ((r * k : ℤ) - s * k) ≠ 5 := fun h5' => by
      have hkd : k ∣ Int.natAbs ((r * k : ℤ) - s * k) := by
        have : (r * k : ℤ) - s * k = (k : ℤ) * ((r : ℤ) - s) := by ring
        rw [this, Int.natAbs_mul, Int.natAbs_natCast]; exact dvd_mul_right k _
      rw [h5'] at hkd
      have hk5 : k = 5 := (Nat.prime_five.eq_one_or_self_of_dvd k hkd).resolve_left (by omega)
      exact h5N (by rw [← huv, hk.2, hk5]; exact ⟨u * 5, by ring⟩)
    exact rep_of_ne _ _ hle hne5 hA
  push Not at htw0
  obtain ⟨ht_pos, hw_pos⟩ : 0 < t ∧ 0 < w := ⟨by omega, by omega⟩
  let X1 := Int.natAbs ((r : ℤ) * t - s * w); let Y1 := r * w + s * t
  let X2 := r * t + s * w; let Y2 := Int.natAbs ((r : ℤ) * w - s * t)
  have hXY1 : X1 ^ 2 + Y1 ^ 2 = N := by
    zify [X1, Y1]; rw [sq_abs]
    have h1 : (r : ℤ) ^ 2 + s ^ 2 = u := by exact_mod_cast hrs
    have h2 : (t : ℤ) ^ 2 + w ^ 2 = v := by exact_mod_cast htw
    have h3 : (u : ℤ) * v = N := by exact_mod_cast huv
    rw [← h3, ← h1, ← h2]; ring
  have hXY2 : X2 ^ 2 + Y2 ^ 2 = N := by
    zify [X2, Y2]; rw [sq_abs]
    have h1 : (r : ℤ) ^ 2 + s ^ 2 = u := by exact_mod_cast hrs
    have h2 : (t : ℤ) ^ 2 + w ^ 2 = v := by exact_mod_cast htw
    have h3 : (u : ℤ) * v = N := by exact_mod_cast huv
    rw [← h3, ← h1, ← h2]; ring
  let A1 := Int.natAbs ((Y1 : ℤ) - X1); let B1 := X1 + Y1
  let A2 := Int.natAbs ((Y2 : ℤ) - X2); let B2 := X2 + Y2
  have hAB1 : A1 ^ 2 + B1 ^ 2 = 2 * N := by
    have : (X1 : ℤ) ^ 2 + Y1 ^ 2 = N := by exact_mod_cast hXY1
    zify [A1, B1]; rw [sq_abs]; linarith
  have hAB2 : A2 ^ 2 + B2 ^ 2 = 2 * N := by
    have : (X2 : ℤ) ^ 2 + Y2 ^ 2 = N := by exact_mod_cast hXY2
    zify [A2, B2]; rw [sq_abs]; linarith
  have hle1 : A1 ≤ B1 := by zify [A1, B1]; rw [abs_le]; constructor <;> omega
  have hle2 : A2 ≤ B2 := by zify [A2, B2]; rw [abs_le]; constructor <;> omega
  by_cases hA1 : A1 = 5
  · refine rep_of_ne A2 B2 hle2 (fun hA2 => ?_) hAB2
    have hBsq : B1 ^ 2 = B2 ^ 2 := by rw [hA1] at hAB1; rw [hA2] at hAB2; omega
    have hB : B1 = B2 := (Nat.pow_left_inj (by decide : 2 ≠ 0)).1 hBsq
    have hS : (X1 : ℤ) + Y1 = X2 + Y2 := by exact_mod_cast hB
    have hP : (X1 : ℤ) * Y1 = X2 * Y2 := by
      have h1 : (X1 : ℤ) ^ 2 + Y1 ^ 2 = N := by exact_mod_cast hXY1
      have h2 : (X2 : ℤ) ^ 2 + Y2 ^ 2 = N := by exact_mod_cast hXY2
      have h2p : 2 * ((X1 : ℤ) * Y1) = 2 * (X2 * Y2) := by
        linear_combination congrArg (· ^ 2) hS - h1 + h2
      omega
    have hfac : ((X1 : ℤ) - X2) * ((X1 : ℤ) - Y2) = 0 := by
      linear_combination (X1 : ℤ) * hS - hP
    rcases mul_eq_zero.1 hfac with h1 | h2
    · have hsq : ((X1 : ℤ)) ^ 2 = ((X2 : ℤ)) ^ 2 := by rw [sub_eq_zero.1 h1]
      dsimp only [X1, X2] at hsq
      rw [Int.natCast_natAbs, sq_abs] at hsq
      push_cast at hsq
      have : (0 : ℤ) < 4 * r * s * t * w := by positivity
      linarith
    · have hy : (Y1 : ℤ) = X2 := by linarith
      dsimp only [Y1, X2] at hy
      push_cast at hy
      have : ((r : ℤ) - s) * ((w : ℤ) - t) = 0 := by linarith
      rcases mul_eq_zero.1 this with h | h
      · exact hrs_ne (by omega)
      · exact htw_ne (by omega)
  · exact rep_of_ne A1 B1 hle1 hA1 hAB1
