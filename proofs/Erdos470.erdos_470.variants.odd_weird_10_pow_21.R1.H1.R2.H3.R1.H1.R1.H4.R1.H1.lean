import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H4_R1
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.FactorisationProperties
import Mathlib.Tactic

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H4.R1.H1`

For both 6-prime supports (`{3, 11, 13, 17, 19, 23}` with `v_3(n) = 2`, and
`{3, 11, 17, 19, 23, 29}` with `v_3(n) ≥ 5`), every abundant integer `n` is pseudoperfect.
A 45-leaf monotone exponent-splitting certificate partitions the exponent vectors into 24
nonabundant regions (refuted by `σ(p^e)/p^e < p/(p-1)`) and 21 minimal abundant bases, each
certified pseudoperfect by an explicit list of at most 10 proper divisors summing to `σ(m) - 2m`,
then lifted to `n` via `pp_of_dvd`.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H1.R1.H4.R1.H1
-- Credit: @emirhanbakir

namespace OMA_Erdos470_SixPrime

open Finset ArithmeticFunction
open scoped BigOperators sigma

private def geomSum (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geomSum p e * p + 1

private lemma geomSum_mul_pred (p e : ℕ) (hp : 1 ≤ p) :
    geomSum p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero =>
    simp only [geomSum, zero_add, pow_one, one_mul]
    omega
  | succ e ih =>
    simp only [geomSum]
    have hp1 : p - 1 + 1 = p := by omega
    have h1 : (geomSum p e * p + 1) * (p - 1) + 1 = (geomSum p e * (p - 1) + 1) * p := by
      have : p - 1 + 1 = p := hp1
      nlinarith
    rw [h1, ih, ← pow_succ]

private lemma geomSum_eq_sum (p e : ℕ) :
    geomSum p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [geomSum]
  | succ e ih =>
    rw [Finset.sum_range_succ', pow_zero, geomSum, ih]
    have h : (∑ k ∈ Finset.range (e + 1), p ^ (k + 1)) =
        (∑ k ∈ Finset.range (e + 1), p ^ k) * p := by
      simp_rw [pow_succ]
      rw [← Finset.sum_mul]
    rw [h]

private lemma geomSum_mono {p e k : ℕ} (hp : 2 ≤ p) (hek : e ≤ k) :
    geomSum p e * p ^ k ≤ geomSum p k * p ^ e := by
  have hp1 : 0 < p - 1 := by omega
  refine Nat.le_of_mul_le_mul_right ?_ hp1
  have h1 : geomSum p e * p ^ k * (p - 1) + p ^ k = p ^ (e + k + 1) := by
    calc geomSum p e * p ^ k * (p - 1) + p ^ k
        = (geomSum p e * (p - 1) + 1) * p ^ k := by ring
      _ = p ^ (e + 1) * p ^ k := by rw [geomSum_mul_pred p e (by omega)]
      _ = p ^ (e + k + 1) := by rw [← pow_add]; congr 1; omega
  have h2 : geomSum p k * p ^ e * (p - 1) + p ^ e = p ^ (e + k + 1) := by
    calc geomSum p k * p ^ e * (p - 1) + p ^ e
        = (geomSum p k * (p - 1) + 1) * p ^ e := by ring
      _ = p ^ (k + 1) * p ^ e := by rw [geomSum_mul_pred p k (by omega)]
      _ = p ^ (e + k + 1) := by rw [← pow_add]; congr 1; omega
  have hpow : p ^ e ≤ p ^ k := Nat.pow_le_pow_right (by omega) hek
  omega

private lemma geomSum_le_pred {p e : ℕ} (hp : 2 ≤ p) :
    geomSum p e * (p - 1) ≤ p * p ^ e := by
  have h := geomSum_mul_pred p e (by omega)
  rw [pow_succ'] at h
  omega

private lemma sigma_prime_pow_eq_geomSum {p : ℕ} (hp : p.Prime) (e : ℕ) :
    σ 1 (p ^ e) = geomSum p e := by
  rw [sigma_one_apply, Nat.divisors_prime_pow hp, Finset.sum_map, geomSum_eq_sum]
  rfl

private def prod6 (f : Fin 6 → ℕ) : ℕ :=
  f 0 * f 1 * f 2 * f 3 * f 4 * f 5

private lemma prod6_eq (f : Fin 6 → ℕ) : prod6 f = ∏ i : Fin 6, f i := by
  simp [prod6, Fin.prod_univ_six]

private lemma sigma_prod6 {P e : Fin 6 → ℕ}
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P) :
    σ 1 (prod6 fun i => P i ^ e i) = prod6 fun i => geomSum (P i) (e i) := by
  rw [prod6_eq, prod6_eq]
  rw [ArithmeticFunction.isMultiplicative_sigma.map_prod (fun i => P i ^ e i) Finset.univ
    (fun i _ j _ hij => ((Nat.coprime_primes (hP i) (hP j)).2 (fun h => hij (hinj h))).pow _ _)]
  refine Finset.prod_congr rfl fun i _ => sigma_prime_pow_eq_geomSum (hP i) (e i)

private lemma abundant_two_mul_lt_sigma {n : ℕ} (ha : n.Abundant) : 2 * n < σ 1 n := by
  have h := Nat.abundant_iff_two_lt_abundancyIndex.mp ha
  unfold Nat.abundancyIndex at h
  rw [← sigma_one_apply] at h
  have hn : (0 : ℚ) < n := by exact_mod_cast ha.pos
  rw [lt_div_iff₀ hn] at h
  exact_mod_cast h

private def listNodup : List ℕ → Bool
  | [] => true
  | a :: t => !t.contains a && listNodup t

private lemma nodup_of_listNodup : ∀ L : List ℕ, listNodup L = true → L.Nodup
  | [], _ => List.nodup_nil
  | a :: t, h => by
    simp [listNodup] at h
    exact List.nodup_cons.mpr ⟨h.1, nodup_of_listNodup t h.2⟩

private def numAt (P : Fin 6 → ℕ) (hi : Fin 6 → Option ℕ) (i : Fin 6) : ℕ :=
  match hi i with
  | some k => geomSum (P i) k
  | none => P i

private def denAt (P : Fin 6 → ℕ) (hi : Fin 6 → Option ℕ) (i : Fin 6) : ℕ :=
  match hi i with
  | some k => P i ^ k
  | none => P i - 1

private inductive Cert
  | nonab : Cert
  | base (rem : List ℕ) : Cert
  | split (idx : Fin 6) (k : ℕ) (left right : Cert) : Cert

private def checkCert (P : Fin 6 → ℕ) (lo : Fin 6 → ℕ) (hi : Fin 6 → Option ℕ) : Cert → Bool
  | .nonab =>
    decide (prod6 (numAt P hi) ≤ 2 * prod6 (denAt P hi))
  | .base rem =>
    let m := prod6 fun i => P i ^ lo i
    let sigm := prod6 fun i => geomSum (P i) (lo i)
    listNodup rem && rem.all (fun x => decide (m % x = 0 ∧ x < m)) &&
      decide (rem.sum + 2 * m = sigm)
  | .split idx k left right =>
    checkCert P lo (Function.update hi idx (some k)) left &&
      checkCert P (Function.update lo idx (k + 1)) hi right

private lemma pseudoperfect_of_rem {m : ℕ} (hm : 0 < m) {rem : List ℕ}
    (hnodup : rem.Nodup)
    (hmem : ∀ x ∈ rem, x ∣ m ∧ x < m)
    (hsum : rem.sum + 2 * m = σ 1 m) :
    m.Pseudoperfect := by
  have hsub : rem.toFinset ⊆ m.properDivisors := by
    intro x hx
    rw [List.mem_toFinset] at hx
    rw [Nat.mem_properDivisors]
    exact hmem x hx
  have hsum_rem : ∑ x ∈ rem.toFinset, x = rem.sum := by
    simpa using List.sum_toFinset (f := id) hnodup
  have hsum_all : ∑ x ∈ m.properDivisors, x + m = σ 1 m := by
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
  refine ⟨hm, m.properDivisors \ rem.toFinset, Finset.sdiff_subset, ?_⟩
  have hsplit : ∑ x ∈ m.properDivisors \ rem.toFinset, x + ∑ x ∈ rem.toFinset, x =
      ∑ x ∈ m.properDivisors, x := Finset.sum_sdiff hsub
  omega

private lemma eval_cert {P : Fin 6 → ℕ}
    (hP : ∀ i, (P i).Prime) (hinj : Function.Injective P)
    {n : ℕ} (hn : 0 < n) (ha : n.Abundant)
    {e : Fin 6 → ℕ} (hn_eq : n = prod6 fun i => P i ^ e i)
    {lo : Fin 6 → ℕ} {hi : Fin 6 → Option ℕ} {c : Cert}
    (hlo : ∀ i, lo i ≤ e i)
    (hhi : ∀ i k, hi i = some k → e i ≤ k)
    (hchk : checkCert P lo hi c = true) :
    n.Pseudoperfect := by
  induction c generalizing lo hi with
  | nonab =>
    exfalso
    simp only [checkCert, decide_eq_true_eq] at hchk
    have hsig : σ 1 n = prod6 fun i => geomSum (P i) (e i) := by
      rw [hn_eq, sigma_prod6 hP hinj]
    have hfactor : ∀ i : Fin 6,
        geomSum (P i) (e i) * denAt P hi i ≤ numAt P hi i * P i ^ e i := by
      intro i
      cases hhi_i : hi i with
      | none =>
        simp only [numAt, denAt, hhi_i]
        exact geomSum_le_pred (hP i).two_le
      | some k =>
        simp only [numAt, denAt, hhi_i]
        exact geomSum_mono (hP i).two_le (hhi i k hhi_i)
    have hprod : (∏ i : Fin 6, geomSum (P i) (e i)) * (∏ i : Fin 6, denAt P hi i) ≤
        (∏ i : Fin 6, numAt P hi i) * (∏ i : Fin 6, P i ^ e i) := by
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      exact Finset.prod_le_prod' fun i _ => hfactor i
    rw [← prod6_eq, ← prod6_eq, ← prod6_eq, ← prod6_eq, ← hsig, ← hn_eq] at hprod
    have hden_pos : 0 < prod6 (denAt P hi) := by
      rw [prod6_eq]
      refine Finset.prod_pos fun i _ => ?_
      cases hhi_i : hi i with
      | none =>
        simp only [denAt, hhi_i]
        have := (hP i).two_le; omega
      | some k =>
        simp only [denAt, hhi_i]
        exact pow_pos (hP i).pos k
    have hle : σ 1 n * prod6 (denAt P hi) ≤ (2 * prod6 (denAt P hi)) * n :=
      hprod.trans (Nat.mul_le_mul_right n hchk)
    have hle2 : σ 1 n ≤ 2 * n := by
      refine Nat.le_of_mul_le_mul_right ?_ hden_pos
      linarith
    have hlt := abundant_two_mul_lt_sigma ha
    omega
  | base rem =>
    simp only [checkCert, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hnodup, hall⟩, hsum⟩
    let m := prod6 fun i => P i ^ lo i
    have hm_pos : 0 < m := by
      dsimp only [m]
      rw [prod6_eq]
      exact Finset.prod_pos fun i _ => pow_pos (hP i).pos _
    have hm_sig : σ 1 m = prod6 fun i => geomSum (P i) (lo i) :=
      sigma_prod6 hP hinj
    have hm_pp : m.Pseudoperfect :=
      pseudoperfect_of_rem hm_pos (nodup_of_listNodup rem hnodup)
        (fun x hx => ⟨Nat.dvd_of_mod_eq_zero (hall x hx).1, (hall x hx).2⟩)
        (by rw [hm_sig]; exact hsum)
    have hm_dvd : m ∣ n := by
      rw [hn_eq]
      dsimp only [m]
      rw [prod6_eq, prod6_eq]
      exact Finset.prod_dvd_prod_of_dvd _ _ fun i _ => Nat.pow_dvd_pow (P i) (hlo i)
    exact OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1.pp_of_dvd hm_dvd hn hm_pp
  | split idx k left right ihl ihr =>
    simp only [checkCert, Bool.and_eq_true] at hchk
    by_cases hle : e idx ≤ k
    · refine ihl hlo (fun i k' hk' => ?_) hchk.1
      by_cases hi_eq : i = idx
      · subst hi_eq
        simp only [Function.update_self, Option.some.injEq] at hk'
        omega
      · simp only [Function.update_of_ne hi_eq] at hk'
        exact hhi i k' hk'
    · refine ihr (fun i => ?_) hhi hchk.2
      by_cases hi_eq : i = idx
      · subst hi_eq
        simp only [Function.update_self]
        omega
      · simp only [Function.update_of_ne hi_eq]
        exact hlo i

private lemma eq_prod6_of_primeFactors {P : Fin 6 → ℕ}
    (hinj : Function.Injective P) {n : ℕ} (hn : n ≠ 0)
    (hpf : n.primeFactors = Finset.univ.image P) :
    n = prod6 fun i => P i ^ n.factorization (P i) := by
  have hfac := Nat.prod_factorization_pow_eq_self hn
  rw [Finsupp.prod, Nat.support_factorization, hpf,
    Finset.prod_image (fun _ _ _ _ h => hinj h), ← prod6_eq] at hfac
  exact hfac.symm

private def P1 : Fin 6 → ℕ
  | 0 => 3 | 1 => 11 | 2 => 13 | 3 => 17 | 4 => 19 | 5 => 23

private def P2 : Fin 6 → ℕ
  | 0 => 3 | 1 => 11 | 2 => 17 | 3 => 19 | 4 => 23 | 5 => 29

private def lo1 : Fin 6 → ℕ
  | 0 => 2 | _ => 1

private def hi1 : Fin 6 → Option ℕ
  | 0 => some 2 | _ => none

private def lo2 : Fin 6 → ℕ
  | 0 => 5 | _ => 1

private def hi2 : Fin 6 → Option ℕ
  | _ => none

private def cert1 : Cert :=
  .split 1 1
    (.split 2 1
      (.nonab)
      (.split 3 1
        (.nonab)
        (.split 4 1
          (.nonab)
          (.split 5 1
            (.nonab)
            (.split 2 2
              (.split 3 2
                (.split 4 2
                  (.nonab)
                  (.base [879810789, 52894803, 350727, 14421, 253, 19, 9, 1]))
                (.base [2361597381, 150461883, 1187329, 18411, 51, 11]))
              (.base [7132501181, 277465721, 2783937, 62491, 2691, 13]))))))
    (.split 2 1
      (.split 3 1
        (.nonab)
        (.split 4 1
          (.split 5 1
            (.nonab)
            (.split 1 2
              (.nonab)
              (.base [9887999, 397969, 1683, 3])))
          (.base [9653501, 273999, 8349, 897, 51, 13])))
      (.split 3 1
        (.split 4 1
          (.split 5 1
            (.split 1 2
              (.split 2 2
                (.nonab)
                (.base [5404113, 112047, 1311, 11, 3, 1]))
              (.base [11685817, 882453, 14421, 187, 3, 1]))
            (.base [86629569, 9793377, 812383, 2907, 221, 9]))
          (.base [117545571, 5110677, 245157, 17043, 99, 11, 3, 1]))
        (.base [137533077, 1993233, 28899, 253, 23, 9])))

private def cert2 : Cert :=
  .split 1 1
    (.nonab)
    (.split 2 1
      (.nonab)
      (.split 3 1
        (.nonab)
        (.split 4 1
          (.nonab)
          (.split 0 5
            (.split 5 1
              (.nonab)
              (.split 1 2
                (.nonab)
                (.split 2 2
                  (.split 3 2
                    (.split 4 2
                      (.split 1 3
                        (.nonab)
                        (.base [3816955485981, 6513619849, 80677971, 271643, 1089, 81]))
                      (.base [19172523533031, 231529578269, 2296385619, 7467471, 23409, 1479, 3, 1]))
                    (.base [49016950094673, 961116668523, 4190362011, 14237289, 1683, 87]))
                  (.base [71828162327097, 180482597273, 1074290877, 2412861, 3933, 33, 3, 1]))))
            (.split 5 1
              (.split 1 2
                (.nonab)
                (.split 0 6
                  (.split 2 2
                    (.split 3 2
                      (.nonab)
                      (.split 4 2
                        (.nonab)
                        (.split 1 3
                          (.nonab)
                          (.split 3 3
                            (.split 1 4
                              (.nonab)
                              (.base [87454779991227, 1060161588783, 19242127773, 804287, 1587, 29, 19, 1]))
                            (.base [613556996012631, 273687413319, 337581189, 245157, 3267, 99, 11, 1])))))
                    (.split 3 2
                      (.split 4 2
                        (.nonab)
                        (.split 1 3
                          (.split 2 3
                            (.nonab)
                            (.split 4 3
                              (.nonab)
                              (.base [444674716933689, 3996714627531, 18245061351, 3461931, 10051, 391, 33, 1])))
                          (.base [638011550383119, 7876685807199, 52615205973, 140524227, 13851, 9])))
                      (.base [44237651750127, 1638431546301, 41906768391, 168095983, 359397, 3553, 121, 17, 3, 1])))
                  (.base [193661853869, 1758975669, 12503007, 70227, 1683, 69, 9, 1])))
              (.base [1471148132463, 15086780577, 267919893, 910803, 841, 11, 3]))))))

private lemma check1 : checkCert P1 lo1 hi1 cert1 = true := by decide

private lemma check2 : checkCert P2 lo2 hi2 cert2 = true := by decide

end OMA_Erdos470_SixPrime

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H1_R1_H4_R1.H1 := by
  intro n _ ha _ hcases
  have hn : 0 < n := ha.pos
  have hn0 : n ≠ 0 := hn.ne'
  rcases hcases with ⟨he3, hpf⟩ | ⟨he3, hpf⟩
  · have hP : ∀ i, (OMA_Erdos470_SixPrime.P1 i).Prime := by
      intro i; fin_cases i <;> decide
    have hinj : Function.Injective OMA_Erdos470_SixPrime.P1 := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [OMA_Erdos470_SixPrime.P1]
    have himg : n.primeFactors = Finset.univ.image OMA_Erdos470_SixPrime.P1 := by
      rw [hpf]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [OMA_Erdos470_SixPrime.P1]
    have hn_eq := OMA_Erdos470_SixPrime.eq_prod6_of_primeFactors hinj hn0 himg
    refine OMA_Erdos470_SixPrime.eval_cert hP hinj hn ha hn_eq ?_ ?_ OMA_Erdos470_SixPrime.check1
    · intro i
      have hmem : OMA_Erdos470_SixPrime.P1 i ∈ n.primeFactors := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hpos : 0 < n.factorization (OMA_Erdos470_SixPrime.P1 i) :=
        (hP i).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem)
      fin_cases i <;> simp [OMA_Erdos470_SixPrime.lo1, OMA_Erdos470_SixPrime.P1] at hpos ⊢ <;> omega
    · intro i k hk
      fin_cases i <;> simp [OMA_Erdos470_SixPrime.hi1] at hk
      subst hk
      simp only [OMA_Erdos470_SixPrime.P1]; omega
  · have hP : ∀ i, (OMA_Erdos470_SixPrime.P2 i).Prime := by
      intro i; fin_cases i <;> decide
    have hinj : Function.Injective OMA_Erdos470_SixPrime.P2 := by
      intro i j h; fin_cases i <;> fin_cases j <;> simp_all [OMA_Erdos470_SixPrime.P2]
    have himg : n.primeFactors = Finset.univ.image OMA_Erdos470_SixPrime.P2 := by
      rw [hpf]
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image, Finset.mem_univ,
        true_and]
      constructor
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
        · exact ⟨3, rfl⟩
        · exact ⟨4, rfl⟩
        · exact ⟨5, rfl⟩
      · rintro ⟨i, rfl⟩
        fin_cases i <;> simp [OMA_Erdos470_SixPrime.P2]
    have hn_eq := OMA_Erdos470_SixPrime.eq_prod6_of_primeFactors hinj hn0 himg
    refine OMA_Erdos470_SixPrime.eval_cert hP hinj hn ha hn_eq ?_ ?_ OMA_Erdos470_SixPrime.check2
    · intro i
      have hmem : OMA_Erdos470_SixPrime.P2 i ∈ n.primeFactors := by
        rw [himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
      have hpos : 0 < n.factorization (OMA_Erdos470_SixPrime.P2 i) :=
        (hP i).factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hmem)
      fin_cases i <;> simp [OMA_Erdos470_SixPrime.lo2, OMA_Erdos470_SixPrime.P2] at hpos ⊢ <;> omega
    · intro i k hk
      fin_cases i <;> simp [OMA_Erdos470_SixPrime.hi2] at hk
