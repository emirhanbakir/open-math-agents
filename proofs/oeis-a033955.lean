import OMAStatements.S_oeis_a033955
import Mathlib

namespace OMA.S_oeis_a033955_proof

open Finset Real
open scoped BigOperators

private lemma card_mul_pred_le_two_mul_sum (T : Finset ℕ) :
    T.card * (T.card - 1) ≤ 2 * ∑ x ∈ T, x := by
  induction h : T.card using Nat.strong_induction_on generalizing T with
  | h n ih =>
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp at h; subst h; simp
    · let m := T.max' hne
      have hm : m ∈ T := max'_mem T hne
      let T' := T.erase m
      have hsub : T' ⊆ range m := fun x hx => mem_range.mpr
        (lt_of_le_of_ne (le_max' T x (mem_of_mem_erase hx)) (ne_of_mem_erase hx))
      have hle : T'.card ≤ m := by simpa using card_le_card hsub
      have hsum : ∑ x ∈ T, x = ∑ x ∈ T', x + m := by
        rw [← add_sum_erase T (fun x => x) hm, add_comm]
      have hcard : T'.card + 1 = n := by rw [card_erase_add_one hm, h]
      rcases hcard' : T'.card with _ | k
      · simp [← hcard, hcard']
      · have hih := ih (k + 1) (by omega) T' hcard'
        rw [hcard'] at hle
        rw [hsum, ← hcard, hcard']
        simp only [Nat.add_sub_cancel] at hih ⊢; nlinarith

private lemma large_prime (p : ℕ) (hp : p.Prime) (hbig : 25600 ≤ p) :
    p < ∑ q ∈ p.primesLE, p % q := by
  let S := p.primesLE \ Nat.primesLE (p / 3)
  have hS : ∀ q ∈ S, p / 3 < q ∧ q ≤ p ∧ q.Prime := fun q hq => by
    obtain ⟨hup, hnot⟩ := mem_sdiff.mp hq
    obtain ⟨hqp, hqpr⟩ := Nat.mem_primesLE.mp hup
    exact ⟨lt_of_not_ge fun hle => hnot (Nat.mem_primesLE.mpr ⟨hle, hqpr⟩), hqp, hqpr⟩
  have hcard : 3 * √(p : ℝ) / 2 + 1 < (S.card : ℝ) := by
    let x : ℝ := p
    let z := √x
    have hx : 25600 ≤ x := by dsimp [x]; exact_mod_cast hbig
    have hz2 : z ^ 2 = x := sq_sqrt (by linarith)
    have hz0 : 0 ≤ z := sqrt_nonneg _
    have hz : 160 ≤ z := by nlinarith
    have hlog2lo : 693 / 1000 ≤ log 2 := by linarith [log_two_gt_d9]
    have hlog2hi : log 2 ≤ 694 / 1000 := by linarith [log_two_lt_d9]
    have hlogx : log x ≤ 841 / 100 + z / 80 := by
      have hx_eq : x = 25600 * (z / 160) ^ 2 := by nlinarith
      have h25 : log 25600 ≤ 15 * log 2 := by
        rw [← show log ((2 : ℝ) ^ (15 : ℕ)) = 15 * log 2 by rw [log_pow]; norm_num]
        exact log_le_log (by norm_num) (by norm_num)
      have hdiv : log (z / 160) ≤ z / 160 - 1 := log_le_sub_one_of_pos (by positivity)
      rw [hx_eq, log_mul (by norm_num) (by positivity), log_pow]
      push_cast; linarith
    have hlogp : log (x + 1) ≤ 2 * log x := by
      rw [← show log (x ^ (2 : ℕ)) = 2 * log x by rw [log_pow]; norm_num]
      exact log_le_log (by positivity) (by nlinarith)
    have hlog4 : log 4 = 2 * log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, log_pow]; norm_num
    have hθlo : x * log 2 - log (x + 1) - 2 * z * log x ≤ Chebyshev.theta x :=
      Chebyshev.theta_ge p
    have hθhi : Chebyshev.theta (x / 3) ≤ 2 * log 2 * (x / 3) := by
      simpa [hlog4] using Chebyshev.theta_le_log4_mul_x (x := x / 3) (by positivity)
    have hθ : (3 * z / 2 + 1) * log x < Chebyshev.theta x - Chebyshev.theta (x / 3) := by
      have h1 := mul_le_mul_of_nonneg_left hlogx (show 0 ≤ 7 * z / 2 + 3 by positivity)
      have h2 := mul_le_mul_of_nonneg_left hlog2lo (show 0 ≤ x / 3 by positivity)
      nlinarith [sq_nonneg (z - 160)]
    have hfloor : ⌊x / 3⌋₊ = p / 3 := by simpa [x] using Nat.floor_div_natCast (p : ℝ) 3
    have hsub : Nat.primesLE (p / 3) ⊆ p.primesLE := fun q hq => by
      obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hq
      exact Nat.mem_primesLE.mpr ⟨hle.trans (Nat.div_le_self p 3), hpr⟩
    have heq : (∑ q ∈ S, log q) = Chebyshev.theta x - Chebyshev.theta (x / 3) := by
      rw [Chebyshev.theta_eq_sum_primesLE_log, Chebyshev.theta_eq_sum_primesLE, hfloor]
      exact eq_sub_of_add_eq (sum_sdiff hsub)
    have hsum : (∑ q ∈ S, log q) ≤ (S.card : ℝ) * log x := by
      calc (∑ q ∈ S, log q) ≤ ∑ _q ∈ S, log x := sum_le_sum fun q hq => by
            have := hS q hq
            exact log_le_log (by exact_mod_cast this.2.2.pos) (by dsimp [x]; exact_mod_cast this.2.1)
        _ = (S.card : ℝ) * log x := by simp
    exact lt_of_mul_lt_mul_right (hθ.trans_le (heq ▸ hsum)) (by positivity : 0 ≤ log x)
  have hp_odd : p % 2 = 1 := by have := hp.eq_two_or_odd; omega
  have hinj : Set.InjOn (p % ·) S := fun q₁ h₁ q₂ h₂ heq => by
    obtain ⟨h1lo, h1hi, h1pr⟩ := hS q₁ h₁
    obtain ⟨h2lo, h2hi, h2pr⟩ := hS q₂ h₂
    have hq1_odd : q₁ % 2 = 1 := by have := h1pr.eq_two_or_odd; omega
    have hq2_odd : q₂ % 2 = 1 := by have := h2pr.eq_two_or_odd; omega
    have hmod : ∀ q, p / 3 < q → q ≤ p →
        (p < 2 * q ∧ p % q = p - q) ∨ (2 * q ≤ p ∧ p % q = p - 2 * q) := fun q hlo hhi => by
      by_cases h2 : p < 2 * q
      · left; refine ⟨h2, ?_⟩
        rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_of_lt (by omega)]
      · right; refine ⟨by omega, ?_⟩
        rw [Nat.mod_eq_sub_mod hhi, Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    dsimp only at heq
    rcases hmod q₁ h1lo h1hi with ⟨_, hm1⟩ | ⟨_, hm1⟩ <;>
      rcases hmod q₂ h2lo h2hi with ⟨_, hm2⟩ | ⟨_, hm2⟩ <;>
      · rw [hm1, hm2] at heq; omega
  have h2p : 2 * p < S.card * (S.card - 1) := by
    have h1 : 1 ≤ S.card := by
      have : (1 : ℝ) < (S.card : ℝ) := by linarith [sqrt_nonneg (p : ℝ)]
      exact_mod_cast this.le
    have hR : (2 * p : ℝ) < (S.card : ℝ) * ((S.card : ℝ) - 1) := by
      have hz0 : 0 ≤ √(p : ℝ) := sqrt_nonneg _
      have hz2 : √(p : ℝ) ^ 2 = p := sq_sqrt (Nat.cast_nonneg p)
      nlinarith
    have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by rw [Nat.cast_sub h1]; simp
    rw [← hsub] at hR; exact_mod_cast hR
  have hbound : S.card * (S.card - 1) ≤ 2 * ∑ q ∈ S, p % q := by
    have h := card_mul_pred_le_two_mul_sum (S.image (p % ·))
    rwa [card_image_of_injOn hinj, sum_image (fun _ hx _ hy hxy => hinj hx hy hxy)] at h
  have hle : ∑ q ∈ S, p % q ≤ ∑ q ∈ p.primesLE, p % q :=
    sum_le_sum_of_subset sdiff_subset
  omega

private def ok (lo : ℕ) : List (ℕ × ℕ × ℕ × ℕ × ℕ) → ℕ → Prop
  | [], hi => hi < lo
  | (u, a, b, c, d) :: tl, hi =>
      a.Prime ∧ b.Prime ∧ c.Prime ∧ d.Prime ∧
      a < b ∧ b < c ∧ c < d ∧ d ≤ lo ∧ u < 2 * a ∧ a + b + c + d < 3 * lo ∧
      ok (u + 1) tl hi

private def blocks : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [
  (81, 41, 43, 47, 53), (105, 53, 59, 61, 67), (141, 71, 73, 79, 83),
  (201, 101, 103, 107, 109), (277, 139, 149, 151, 157), (393, 197, 199, 211, 223),
  (561, 281, 283, 293, 307), (817, 409, 419, 421, 431), (1201, 601, 607, 613, 617),
  (1765, 883, 887, 907, 911), (2613, 1307, 1319, 1321, 1327), (3865, 1933, 1949, 1951, 1973),
  (5773, 2887, 2897, 2903, 2909), (8593, 4297, 4327, 4337, 4339), (12841, 6421, 6427, 6449, 6451),
  (19237, 9619, 9623, 9629, 9631), (25599, 14419, 14423, 14431, 14437)]

private lemma blocks_ok : ok 64 blocks 25599 := by
  simp only [blocks, ok]; norm_num

private lemma ok_sound (lo hi : ℕ) (bs : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (h : ok lo bs hi)
    (p : ℕ) (hlo : lo ≤ p) (hhi : p ≤ hi) : p < ∑ q ∈ p.primesLE, p % q := by
  induction bs generalizing lo with
  | nil => simp [ok] at h; omega
  | cons bk bs ih =>
    rcases bk with ⟨u, a, b, c, d⟩
    obtain ⟨ha, hb, hc, hd, hab, hbc, hcd, hdlo, hua, hsum, htl⟩ := h
    by_cases hu : p ≤ u
    · have hmod : ∀ q, q ≤ p → p < 2 * q → p % q = p - q := fun q h1 h2 => by
        rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]
      have hsub : ({a, b, c, d} : Finset ℕ) ⊆ p.primesLE := fun q hq => by
        simp only [mem_insert, mem_singleton] at hq
        rcases hq with rfl | rfl | rfl | rfl <;> exact Nat.mem_primesLE.mpr ⟨by omega, ‹_›⟩
      have hle := sum_le_sum_of_subset (f := fun q => p % q) hsub
      rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_pair (by omega),
        hmod a (by omega) (by omega), hmod b (by omega) (by omega),
        hmod c (by omega) (by omega), hmod d (by omega) (by omega)] at hle
      omega
    · exact ih (u + 1) htl (by omega)

private lemma small_prime (p : ℕ) (hp : p.Prime) (hlo : 17 ≤ p) (hhi : p < 64) :
    p < ∑ q ∈ p.primesLE, p % q :=
  (by decide +kernel : ∀ p < 64, 17 ≤ p → p.Prime → p < ∑ q ∈ p.primesLE, p % q) p hhi hlo hp

private lemma sum_primesLE_eq (n : ℕ) :
    (∑ q ∈ (Nat.nth Nat.Prime n).primesLE, Nat.nth Nat.Prime n % q) =
      ∑ k ∈ range n, Nat.nth Nat.Prime n % Nat.nth Nat.Prime k := by
  let f : ℕ ↪ ℕ := ⟨Nat.nth Nat.Prime, (Nat.nth_strictMono Nat.infinite_setOfPred_prime).injective⟩
  have hmap : (range (n + 1)).map f = (f n).primesLE := by
    ext q; simp only [mem_map, mem_range, Nat.mem_primesLE]
    refine ⟨?_, ?_⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨(Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega),
        Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime k⟩
    · rintro ⟨hq, hpr⟩
      refine ⟨Nat.count Nat.Prime q, ?_, Nat.nth_count hpr⟩
      have hk := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
        (show f (Nat.count Nat.Prime q) ≤ f n by simpa [f, Nat.nth_count hpr] using hq)
      omega
  change (∑ q ∈ (f n).primesLE, f n % q) = ∑ k ∈ range n, f n % f k
  rw [← hmap, sum_map, sum_range_succ, Nat.mod_self, add_zero]

end OMA.S_oeis_a033955_proof

open OMA.S_oeis_a033955_proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a033955.main := by
  intro n hn
  rw [← sum_primesLE_eq]
  let p := Nat.nth Nat.Prime n
  change p < ∑ q ∈ p.primesLE, p % q
  have hp : p.Prime := Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime n
  have h17 : Nat.nth Nat.Prime 6 = 17 := by
    have hcnt : Nat.count Nat.Prime 17 = 6 := by decide +kernel
    simpa only [hcnt] using Nat.nth_count (show Nat.Prime 17 by decide +kernel)
  have hp17 : 17 ≤ p := h17 ▸ (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega)
  by_cases h64 : p < 64
  · exact small_prime p hp hp17 h64
  · by_cases hbig : p < 25600
    · exact ok_sound 64 25599 blocks blocks_ok p (by omega) (by omega)
    · exact large_prime p hp (by omega)
