import FormalConjectures.ErdosProblems.«1047»
import Mathlib.Analysis.Complex.OpenMapping

-- Credit: @emirhanbakir

open Polynomial Set Complex Erdos1047

theorem OMA.solution : type_of% @Erdos1047.erdos_1047.variants.goodman := by
  let p : ℂ[X] := (X ^ 2 + 1) * (X - C 2) ^ 2
  let c : ℝ := (5 : ℝ) ^ ((3 : ℝ) / 2) / 4
  let S := strictSublevelSet p c
  let q (x y : ℝ) := ((x ^ 2 - y ^ 2 + 1) ^ 2 + (2 * x * y) ^ 2) * ((x - 2) ^ 2 + y ^ 2) ^ 2
  have hc : 0 < c := by positivity
  have hS (z : ℂ) : z ∈ S ↔ q z.re z.im < 125 / 16 := by
    have hc2 : c ^ 2 = 125 / 16 := by
      dsimp [c]; rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    change ‖p.eval z‖ < c ↔ _
    rw [← sq_lt_sq₀ (norm_nonneg _) hc.le, hc2, show ‖p.eval z‖ ^ 2 = q z.re z.im by
      calc ‖p.eval z‖ ^ 2 = ‖z ^ 2 + 1‖ ^ 2 * (‖z - 2‖ ^ 2) ^ 2 := by simp [p]; ring
        _ = q z.re z.im := by
          rw [Complex.sq_norm, Complex.sq_norm]
          simp only [normSq_apply, pow_two, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
            one_re, one_im, re_ofNat, im_ofNat, q]; ring]
  have hroot {z : ℂ} (hz : z ∈ S) : ∃ r ∈ connectedComponentIn S z, p.eval r = 0 := by
    let C := connectedComponentIn S z
    have hopen : IsOpenMap p.eval :=
      (AnalyticOnNhd.is_constant_or_isOpenMap (fun v _ => p.differentiable.analyticAt v)).resolve_left
        fun ⟨w, hw⟩ => by have := (hw 0).trans (hw 2).symm; simp [p] at this
    have hpre : IsPreconnected (closure C ∩ S) :=
      (isConnected_connectedComponentIn_iff.2 hz).isPreconnected.subset_closure
        (fun v hv => ⟨subset_closure hv, connectedComponentIn_subset S z hv⟩) inter_subset_left
    have hpart : closure C ∩ S ⊆ C :=
      hpre.subset_connectedComponentIn ⟨subset_closure (mem_connectedComponentIn hz), hz⟩ inter_subset_right
    exact (convex_ball (0 : ℂ) c).isPreconnected.subset_of_closure_inter_subset
      (hopen C (isOpen_lt p.continuous.norm continuous_const).connectedComponentIn)
      ⟨p.eval z, by simpa [S, strictSublevelSet] using hz, z, mem_connectedComponentIn hz, rfl⟩
      (fun w hw => let ⟨v, hv, hvw⟩ := p.isClosedMap_eval.closure_image_subset C hw.1
        ⟨v, hpart ⟨hv, by simpa [S, strictSublevelSet, hvw] using hw.2⟩, hvw⟩)
      (Metric.mem_ball_self hc)
  let U : Fin 3 → Set ℂ := ![{z | z.re < 1 / 2 ∧ z.im < 0}, {z | z.re < 1 / 2 ∧ 0 < z.im}, {z | 1 / 2 < z.re}]
  have hUo (i : Fin 3) : IsOpen (U i) := by
    fin_cases i
    · exact (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_im continuous_const)
    · exact (isOpen_lt continuous_re continuous_const).inter (isOpen_lt continuous_const continuous_im)
    · exact isOpen_lt continuous_const continuous_re
  have hUd : Pairwise fun i j => Disjoint (U i) (U j) := fun i j hij =>
    disjoint_left.2 fun z h1 h2 => by fin_cases i <;> fin_cases j <;> simp_all [U] <;> linarith
  have hUc {z : ℂ} (hz : z ∈ S) : ∃ i, z ∈ U i := by
    rw [hS] at hz
    rcases lt_or_gt_of_ne (show z.re ≠ 1 / 2 from fun h => by
      rw [h] at hz
      have : q (1 / 2) z.im = 125 / 16 + (z.im ^ 2 - 1 / 4) ^ 2 * (z.im ^ 4 + 7 / 2 * z.im ^ 2 + 25 / 16) := by
        dsimp [q]; ring
      nlinarith [sq_nonneg (z.im ^ 2 - 1 / 4), sq_nonneg (z.im ^ 2)]) with hlt | hgt
    · rcases lt_or_gt_of_ne (show z.im ≠ 0 from fun h => by
        rw [h] at hz; set t := 1 / 2 - z.re; have ht : 0 ≤ t := sub_nonneg.2 hlt.le
        have : q z.re 0 = (45 / 16 + t * (3 / 2 + t / 2 + 2 * t ^ 2 + t ^ 3)) ^ 2 := by dsimp [q, t]; ring
        have : 0 ≤ t * (3 / 2 + t / 2 + 2 * t ^ 2 + t ^ 3) := by positivity
        nlinarith) with hi | hi
      exacts [⟨0, hlt, hi⟩, ⟨1, hlt, hi⟩]
    · exact ⟨2, hgt⟩
  have hUcomp {z w : ℂ} {i : Fin 3} (hz : z ∈ S) (hzi : z ∈ U i)
      (hw : w ∈ connectedComponentIn S z) : w ∈ U i :=
    (isConnected_connectedComponentIn_iff.2 hz).isPreconnected.subset_left_of_subset_union
      (hUo i) (isOpen_biUnion fun j _ => hUo j)
      (disjoint_iUnion₂_right.2 fun j hj => hUd (Ne.symm hj))
      (fun v hv => let ⟨j, hj⟩ := hUc (connectedComponentIn_subset S z hv)
        if h : j = i then Or.inl (h ▸ hj) else Or.inr (mem_biUnion h hj))
      ⟨z, mem_connectedComponentIn hz, hzi⟩ hw
  let R : Fin 3 → ℂ := ![-I, I, 2]
  have hRm (i : Fin 3) : R i ∈ S := by fin_cases i <;> simp [S, strictSublevelSet, R, p, hc]
  have hRU (i : Fin 3) : R i ∈ U i := by fin_cases i <;> norm_num [R, U]
  have hcomp {z : ℂ} (hz : z ∈ S) : ∃ i, connectedComponentIn S z = connectedComponentIn S (R i) := by
    obtain ⟨r, hr, h0⟩ := hroot hz
    have : (r + I) * (r - I) * (r - 2) ^ 2 = 0 := by
      linear_combination (by simpa [p] using h0 : (r ^ 2 + 1) * (r - 2) ^ 2 = 0) - (r - 2) ^ 2 * I_sq
    simp only [mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0), sub_eq_zero, add_eq_zero_iff_eq_neg] at this
    rcases this with (rfl | rfl) | rfl
    exacts [⟨0, connectedComponentIn_eq hr⟩, ⟨1, connectedComponentIn_eq hr⟩, ⟨2, connectedComponentIn_eq hr⟩]
  have heq : componentsIn S = range fun i => connectedComponentIn S (R i) :=
    ext fun t => ⟨fun ⟨z, hz, ht⟩ => (hcomp hz).imp fun i hi => hi.symm.trans ht.symm,
      fun ⟨i, hi⟩ => ⟨R i, hRm i, hi.symm⟩⟩
  have hinj : Function.Injective fun i => connectedComponentIn S (R i) := fun i j hij => by
    dsimp at hij; by_contra hne
    exact disjoint_left.1 (hUd hne) (hUcomp (hRm i) (hRU i) (hij ▸ mem_connectedComponentIn (hRm j))) (hRU j)
  refine ⟨by rw [heq, ncard_range_of_injective hinj]; simp, connectedComponentIn S (R 2),
    heq ▸ ⟨2, rfl⟩, fun hconv => ?_⟩
  have h2 {w : ℂ} (hw : w ∈ S) (hw2 : 1 / 2 < w.re) : w ∈ connectedComponentIn S (R 2) := by
    obtain ⟨i, hi⟩ := hcomp hw
    have : i = 2 := by
      by_contra hne
      exact disjoint_left.1 (hUd hne) (hUcomp (hRm i) (hRU i) (hi ▸ mem_connectedComponentIn hw)) hw2
    exact this ▸ hi ▸ mem_connectedComponentIn hw
  let a : ℂ := 51 / 100
  have hmid := connectedComponentIn_subset S (R 2) (hconv
    (h2 ((hS _).2 (by norm_num [a, q])) (by norm_num [a]))
    (h2 ((hS _).2 (by norm_num [a, q])) (by norm_num [a]))
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) :
    (1 / 2 : ℝ) • (a - I / 2) + (1 / 2 : ℝ) • (a + I / 2) ∈ _)
  rw [show (1 / 2 : ℝ) • (a - I / 2) + (1 / 2 : ℝ) • (a + I / 2) = a by simp [real_smul]; ring, hS] at hmid
  norm_num [a, q] at hmid
