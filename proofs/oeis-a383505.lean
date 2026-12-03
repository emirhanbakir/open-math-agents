import OMAStatements.S_oeis_a383505
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

open Finset

theorem OMA.solution : type_of% @OMA.S_oeis_a383505.main := by
  intro p hp
  have hp2 : 2 ≤ p := hp.two_le
  have hq : 4 ≤ p ^ 2 := by nlinarith
  constructor
  · rcases eq_or_lt_of_le hp2 with rfl | hp3
    · decide
    have hmul : p ^ 2 * ((p ^ 2 - 1) * p ^ 2).choose (p ^ 2) =
        ((p ^ 2 - 1) * p ^ 2) * ((p ^ 2 - 1) * p ^ 2 - 1).choose (p ^ 2 - 1) := by
      have h := Nat.add_one_mul_choose_eq ((p ^ 2 - 1) * p ^ 2 - 1) (p ^ 2 - 1)
      have h1 : (p ^ 2 - 1) * p ^ 2 - 1 + 1 = (p ^ 2 - 1) * p ^ 2 :=
        Nat.sub_add_cancel (Nat.mul_pos (by omega) (by omega))
      have h2 : p ^ 2 - 1 + 1 = p ^ 2 := by omega
      rw [h1, h2] at h; linarith
    have hred : ((p ^ 2 - 1) * p ^ 2).choose (p ^ 2) =
        (p ^ 2 - 1) * ((p ^ 2 - 1) * p ^ 2 - 1).choose (p ^ 2 - 1) :=
      Nat.eq_of_mul_eq_mul_left (by positivity : 0 < p ^ 2) (by rw [hmul]; ring)
    rw [hred]
    suffices h1 : ((p ^ 2 - 1) * p ^ 2 - 1).choose (p ^ 2 - 1) ≡ 1 [MOD p ^ 2] by
      simpa using (Nat.ModEq.refl (p ^ 2 - 1)).mul h1
    set q := p ^ 2
    set m := q - 1
    have hprod_desc : ∀ k ≤ m * q - 1,
        (m * q - 1).descFactorial k = ∏ j ∈ Ico 1 (k + 1), (m * q - j) := fun k => by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Nat.descFactorial_succ, prod_Ico_succ_top (by omega), ih (by omega), mul_comm]
        congr 1; omega
    have hfac : ∀ k, k.factorial = ∏ j ∈ Ico 1 (k + 1), j := fun k => by
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.factorial_succ, prod_Ico_succ_top (by omega), ih, mul_comm]
    have hsplit (f : ℕ → ℕ) : ∏ j ∈ Ico 1 q, f j =
        (∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), f j) *
        ∏ t ∈ Ico 1 p, f (p * t) := by
      rw [← prod_filter_mul_prod_filter_not (Ico 1 q) (fun j => ¬ p ∣ j)]
      congr 1
      refine prod_bij (fun j _ => j / p) ?_ ?_ ?_ ?_
      · intro j hj
        simp only [mem_filter, mem_Ico, not_not] at hj
        exact mem_Ico.2 ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hj.2) hp.pos,
          (Nat.div_lt_iff_lt_mul hp.pos).2 (by rw [← sq]; exact hj.1.2)⟩
      · intro a ha b hb hab
        simp only [mem_filter, not_not] at ha hb
        rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
      · intro t ht
        rw [mem_Ico] at ht
        exact ⟨p * t, mem_filter.2 ⟨mem_Ico.2 ⟨by nlinarith, by dsimp [q]; nlinarith⟩, by simp⟩,
          Nat.mul_div_cancel_left t hp.pos⟩
      · intro j hj
        simp only [mem_filter, not_not] at hj
        rw [Nat.mul_div_cancel' hj.2]
    have hR := hprod_desc m (by have : m * 2 ≤ m * q := Nat.mul_le_mul_left m (by omega); omega)
    have hL := hfac m
    rw [show m + 1 = q by omega] at hR hL
    rw [hsplit] at hR hL
    have hR2 : ∏ t ∈ Ico 1 p, (m * q - p * t) = p ^ (p - 1) * ∏ t ∈ Ico 1 p, (m * p - t) := by
      have : ∀ t ∈ Ico 1 p, m * q - p * t = p * (m * p - t) := fun t ht => by
        rw [mem_Ico] at ht
        have : m * q = p * (m * p) := by dsimp [q]; ring
        rw [this, ← Nat.mul_sub]
      rw [prod_congr rfl this, prod_mul_distrib, prod_const, Nat.card_Ico]
    have hL2 : ∏ t ∈ Ico 1 p, (p * t) = p ^ (p - 1) * ∏ t ∈ Ico 1 p, t := by
      rw [prod_mul_distrib, prod_const, Nat.card_Ico]
    rw [hR2] at hR; rw [hL2] at hL
    have hmain : (∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), (m * q - j)) *
        (∏ t ∈ Ico 1 p, (m * p - t)) =
        ((∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), j) * ∏ t ∈ Ico 1 p, t) *
        (m * q - 1).choose m := by
      apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos (p - 1))
      have h1 : (m * q - 1).descFactorial m = m.factorial * (m * q - 1).choose m := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      rw [hR, hL] at h1; linarith
    have hcop1 : Nat.Coprime (∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), j) q :=
      Nat.Coprime.prod_left fun j hj =>
        (hp.coprime_iff_not_dvd.2 (mem_filter.1 hj).2).symm.pow_right 2
    have hcop2 : Nat.Coprime (∏ t ∈ Ico 1 p, t) q :=
      Nat.Coprime.prod_left fun t ht => by
        rw [mem_Ico] at ht
        exact (Nat.coprime_of_lt_prime (by omega) ht.2 hp).symm.pow_right 2
    have hU : Nat.Coprime ((∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), j) * ∏ t ∈ Ico 1 p, t) q :=
      hcop1.mul_left hcop2
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcast : (((∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), j) * ∏ t ∈ Ico 1 p, t : ℕ) : ZMod q) *
        (((m * q - 1).choose m : ℕ) : ZMod q) =
        (((∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), (m * q - j)) *
          ∏ t ∈ Ico 1 p, (m * p - t) : ℕ) : ZMod q) := by
      simpa [Nat.cast_mul] using congrArg (Nat.cast (R := ZMod q)) hmain.symm
    have hunit : IsUnit (((∏ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j), j) * ∏ t ∈ Ico 1 p, t : ℕ) : ZMod q) :=
      (ZMod.isUnit_iff_coprime _ _).2 hU
    apply hunit.mul_left_cancel
    rw [Nat.cast_one, mul_one, hcast, Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, Nat.cast_prod,
      Nat.cast_prod, Nat.cast_prod]
    congr 1
    · have hcard : Even ((Ico 1 q).filter (fun j => ¬ p ∣ j)).card := by
        have htot := card_filter_add_card_filter_not (s := Ico 1 q) (p := fun j => ¬ p ∣ j)
        have hdiv : ((Ico 1 q).filter (fun j => ¬ ¬ p ∣ j)).card = p - 1 := by
          refine (card_bij (fun j _ => j / p) ?_ ?_ ?_).trans (Nat.card_Ico 1 p)
          · intro j hj
            simp only [mem_filter, mem_Ico, not_not] at hj
            exact mem_Ico.2 ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hj.2) hp.pos,
              (Nat.div_lt_iff_lt_mul hp.pos).2 (by rw [← sq]; exact hj.1.2)⟩
          · intro a ha b hb hab
            simp only [mem_filter, not_not] at ha hb
            rw [← Nat.mul_div_cancel' ha.2, ← Nat.mul_div_cancel' hb.2, hab]
          · intro t ht
            rw [mem_Ico] at ht
            exact ⟨p * t, mem_filter.2 ⟨mem_Ico.2 ⟨by nlinarith, by dsimp [q]; nlinarith⟩, by simp⟩,
              Nat.mul_div_cancel_left t hp.pos⟩
        rw [Nat.card_Ico, hdiv] at htot
        have : ((Ico 1 q).filter (fun j => ¬ p ∣ j)).card = p * (p - 1) := by
          have : q - 1 = p * (p - 1) + (p - 1) := by
            have hq1 : 1 ≤ p ^ 2 := by omega
            dsimp [q]; zify [hp.one_le, hq1]; ring
          omega
        rw [this]
        rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
        · omega
        · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
      have hterm : ∀ j ∈ (Ico 1 q).filter (fun j => ¬ p ∣ j),
          ((m * q - j : ℕ) : ZMod q) = -(j : ZMod q) := fun j hj => by
        rw [mem_filter, mem_Ico] at hj
        rw [Nat.cast_sub (by have : q ≤ m * q := Nat.le_mul_of_pos_left q (by omega); omega),
          Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
      rw [prod_congr rfl hterm, prod_neg, hcard.neg_one_pow, one_mul]
    · have hp_odd : Even (p - 1) := by
        rcases hp.eq_two_or_odd' with rfl | ⟨k, rfl⟩
        · omega
        · exact ⟨k, by omega⟩
      have hterm : ∀ t ∈ Ico 1 p, ((m * p - t : ℕ) : ZMod q) = -(t : ZMod q) - (p : ZMod q) := fun t ht => by
        rw [mem_Ico] at ht
        have hsub : m * p + p = q * p := by
          have hq1 : 1 ≤ p ^ 2 := by omega
          dsimp [m, q]; zify [hq1]; ring
        have : ((m * p - t : ℕ) : ZMod q) + (t : ZMod q) + (p : ZMod q) = 0 := by
          have h1 : (m * p - t) + t + p = q * p := by
            have : t ≤ m * p := by have : p ≤ m * p := Nat.le_mul_of_pos_left p (by omega); omega
            omega
          exact_mod_cast (by rw [h1, Nat.cast_mul, ZMod.natCast_self, zero_mul] :
            (((m * p - t) + t + p : ℕ) : ZMod q) = 0)
        linear_combination this
      have hp0 : ((p : ZMod q)) ^ 2 = 0 := by
        rw [← Nat.cast_pow]; exact ZMod.natCast_self q
      have hpair : ∀ k, 2 * k ≤ p - 1 →
          ∏ t ∈ Ico 1 (k + 1), (((t : ZMod q) + p) * (((p - t : ℕ) : ZMod q) + p)) =
          ∏ t ∈ Ico 1 (k + 1), ((t : ZMod q) * ((p - t : ℕ) : ZMod q)) := fun k hk => by
        refine prod_congr rfl fun t ht => ?_
        rw [mem_Ico] at ht
        have htp : ((t : ZMod q) + ((p - t : ℕ) : ZMod q)) = (p : ZMod q) := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
        linear_combination (p : ZMod q) * htp + 2 * hp0
      have ⟨h, hh⟩ := hp_odd
      have hsym (f : ℕ → ZMod q) : ∏ t ∈ Ico 1 p, f t =
          ∏ t ∈ Ico 1 (h + 1), f t * f (p - t) := by
        rw [prod_mul_distrib, ← prod_Ico_consecutive f (by omega : 1 ≤ h + 1) (by omega : h + 1 ≤ p),
          prod_Ico_reflect f 1 (by omega : h + 1 ≤ p + 1),
          show p + 1 - (h + 1) = h + 1 by omega, show p + 1 - 1 = p by omega]
      rw [prod_congr rfl hterm, show (∏ t ∈ Ico 1 p, (-(t : ZMod q) - p)) =
          ∏ t ∈ Ico 1 p, -((t : ZMod q) + p) from prod_congr rfl fun _ _ => by ring,
        prod_neg, Nat.card_Ico, hp_odd.neg_one_pow, one_mul, hsym, hsym]
      exact hpair h (by omega)
  · intro k hk hmod
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · rw [zero_mul, Nat.choose_zero_succ] at hmod
      rw [Nat.ModEq, Nat.zero_mod, Nat.mod_eq_of_lt (by omega)] at hmod; omega
    have hmul : (k + 1) * (k * p ^ 2).choose (k + 1) =
        k * p ^ 2 * (k * p ^ 2 - 1).choose k := by
      have h := Nat.add_one_mul_choose_eq (k * p ^ 2 - 1) k
      have h1 : k * p ^ 2 - 1 + 1 = k * p ^ 2 := Nat.sub_add_cancel (by nlinarith)
      rw [h1] at h; linarith
    have hdvd : p ^ 2 ∣ (k + 1) * (k * p ^ 2).choose (k + 1) := ⟨k * (k * p ^ 2 - 1).choose k, by linarith⟩
    have hnd : ¬ p ∣ (k * p ^ 2).choose (k + 1) := by
      intro hp_dvd
      have h1 : p ∣ p ^ 2 - 1 := by
        have hmodp : (k * p ^ 2).choose (k + 1) ≡ p ^ 2 - 1 [MOD p] :=
          hmod.of_dvd (dvd_pow_self p (by decide))
        exact (Nat.modEq_zero_iff_dvd.1 (hmodp.symm.trans (Nat.modEq_zero_iff_dvd.2 hp_dvd)))
      have h2 : p ∣ 1 := (Nat.dvd_sub_iff_right (by omega : 1 ≤ p ^ 2) (dvd_pow_self p (by decide))).1 h1
      exact hp.not_dvd_one h2
    have hcop : Nat.Coprime (p ^ 2) ((k * p ^ 2).choose (k + 1)) :=
      (hp.coprime_iff_not_dvd.2 hnd).pow_left 2
    have hdvd' : p ^ 2 ∣ k + 1 := hcop.dvd_of_dvd_mul_right hdvd
    have := Nat.le_of_dvd (by omega) hdvd'
    omega
