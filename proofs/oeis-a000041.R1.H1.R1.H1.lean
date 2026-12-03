import OMAReductions.R_oeis_a000041_R1_H1_R1

-- Step oeis-a000041.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a000041.R1.H1.R1
-- Credit: @emirhanbakir
-- H1 := ∀ n y p : ℕ, 150 < n → n ≤ 10000 → Nat.Prime p → 1 < y → OMA.S_oeis_a000041.a n ≠ y ^ p

namespace OMA.P_oeis_a000041_R1_H1_R1_H1

open PowerSeries
open scoped PowerSeries.WithPiTopology

/-! ### Part 1: Euler's pentagonal number theorem for `OMA.S_oeis_a000041.a` -/

private theorem pentagonalSeries_mul_genFun :
    PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = 1 := by
  let _ : TopologicalSpace ℤ := ⊥
  have _ : DiscreteTopology ℤ := ⟨rfl⟩
  have hfactor : ∀ i : ℕ,
      (1 - X ^ (i + 1) : ℤ⟦X⟧) *
        ((1 : ℤ⟦X⟧) + ∑' j : ℕ, (1 : ℤ) • X ^ ((i + 1) * (j + 1))) = 1 := by
    intro i
    rw [mul_comm]
    set d := i + 1
    have hd : 0 < d := Nat.succ_pos i
    let f1 : ℕ → ℕ → ℤ := fun _ _ => 1
    set S : ℤ⟦X⟧ := 1 + ∑' j : ℕ, f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))
    have hS_coeff : ∀ m : ℕ, S.coeff m = if d ∣ m then 1 else 0 := by
      intro m
      have hsum := (Nat.Partition.summable_genFun_term f1 i).map_tsum _
        (PowerSeries.WithPiTopology.continuous_coeff ℤ m)
      have hadd : S.coeff m = (1 : ℤ⟦X⟧).coeff m +
          ∑' j : ℕ, (coeff m) (f1 (i + 1) (j + 1) • X ^ ((i + 1) * (j + 1))) :=
        (map_add (coeff m) 1 _).trans (congrArg ((coeff m 1) + ·) hsum)
      rw [hadd, coeff_one]
      simp only [f1, one_smul, coeff_X_pow]
      rcases eq_or_ne m 0 with rfl | hm0
      · simp only [↓reduceIte, dvd_zero]
        have : ∀ x : ℕ, 0 ≠ (i + 1) * (x + 1) := fun x => (Nat.mul_pos hd (Nat.succ_pos x)).ne
        simp [this]
      · simp only [hm0, ↓reduceIte, zero_add]
        by_cases hdm : d ∣ m
        · obtain ⟨q, rfl⟩ := hdm
          have hq : 0 < q := by
            rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq
            · simp at hm0
            · exact hq
          rw [if_pos ⟨q, rfl⟩, tsum_eq_single (q - 1)]
          · simp [d, Nat.sub_add_cancel hq]
          · intro b hb
            have : (i + 1) * q ≠ (i + 1) * (b + 1) := by
              intro heq
              have := Nat.eq_of_mul_eq_mul_left hd heq
              omega
            simp [d, this]
        · rw [if_neg hdm]
          convert tsum_zero with b
          have : m ≠ (i + 1) * (b + 1) := fun h => hdm ⟨b + 1, h⟩
          simp [this]
    ext m
    rw [mul_sub, mul_one, map_sub, coeff_mul_X_pow', hS_coeff]
    rcases eq_or_ne m 0 with rfl | hm0
    · have : ¬ d ≤ 0 := by omega
      simp [this]
    · simp only [coeff_one, hm0, ↓reduceIte]
      by_cases hdm : d ≤ m
      · rw [if_pos hdm, hS_coeff]
        by_cases h : d ∣ m
        · obtain ⟨q, rfl⟩ := h
          have hsub_dvd : d ∣ d * q - d := ⟨q - 1, (Nat.mul_sub_one d q).symm⟩
          rw [if_pos ⟨q, rfl⟩, if_pos hsub_dvd, sub_self]
        · have hsub_ndvd : ¬ d ∣ m - d := by
            rintro ⟨q, hq⟩
            exact h ⟨q + 1, by rw [Nat.mul_succ]; omega⟩
          rw [if_neg h, if_neg hsub_ndvd, sub_self]
      · have hndvd : ¬ d ∣ m := fun h => hdm (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) h)
        simp [hdm, hndvd]
  have h1 := PowerSeries.WithPiTopology.hasProd_one_sub_X_pow ℤ
  have h2 := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
  have hmul : HasProd (fun _ : ℕ => (1 : ℤ⟦X⟧))
      (PowerSeries.pentagonalSeries ℤ * Nat.Partition.genFun (fun _ _ => (1 : ℤ))) :=
    (h1.mul h2).congr fun s => Finset.prod_congr rfl fun i _ => hfactor i
  exact hmul.unique hasProd_one

private theorem coeff_genFun_eq_a (m : ℕ) :
    (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff m = (OMA.S_oeis_a000041.a m : ℤ) := by
  rw [Nat.Partition.coeff_genFun]
  simp [OMA.S_oeis_a000041.a, Finsupp.prod]

private theorem pent_conv_a (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1),
      (OMA.S_oeis_a000041.a i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i) =
      if n = 0 then 1 else 0 := by
  have hmul := congrArg (PowerSeries.coeff n) pentagonalSeries_mul_genFun
  rw [PowerSeries.coeff_one, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
        (PowerSeries.pentagonalSeries ℤ).coeff i *
          (Nat.Partition.genFun (fun _ _ => (1 : ℤ))).coeff j)] at hmul
  rw [← hmul]
  rw [← Finset.sum_range_reflect (fun i =>
    (OMA.S_oeis_a000041.a i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i)) (n + 1)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjle : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hsub : n - (n - j) = j := Nat.sub_sub_self hjle
  have hsub1 : n + 1 - 1 - j = n - j := by omega
  rw [hsub1, hsub, coeff_genFun_eq_a, mul_comm]

/-! ### Part 2: Kronecker-packed exact table of `p(0) .. p(10000)` -/

private def B : ℕ := 740
private def N : ℕ := 10000
private def base : ℕ := 2 ^ B
private def bound354 : ℕ := 36695977855841144185773134324833391052745039826692497979801421430190766017415756929120296849762010984873984

private theorem bound354_eq : bound354 = 2 ^ 354 := by decide +kernel

private def g1 (k : ℕ) : ℕ := k * (3 * k - 1) / 2
private def g2 (k : ℕ) : ℕ := k * (3 * k + 1) / 2

private def buildPhi (k : ℕ) (pos neg : ℕ) : ℕ × ℕ :=
  match k with
  | 0 => (pos, neg)
  | k' + 1 =>
    let add := Nat.pow 2 (B * g1 (k' + 1)) + Nat.pow 2 (B * g2 (k' + 1))
    if (k' + 1) % 2 == 0 then buildPhi k' (pos + add) neg
    else buildPhi k' pos (neg + add)

private def phiPair : ℕ × ℕ := buildPhi 81 1 0
private def phiPos : ℕ := phiPair.1
private def phiNeg : ℕ := phiPair.2

private def newtonStep (P m : ℕ) : ℕ :=
  let nextM := min (2 * m) (N + 1)
  let need := nextM - m
  let modM := Nat.pow 2 (B * m)
  let modNext := Nat.pow 2 (B * nextM)
  let modNeed := Nat.pow 2 (B * need)
  let pp := phiPos % modNext
  let pn := phiNeg % modNext
  let aHi := ((pp * P) / modM) % modNeed
  let bHi := ((pn * P) / modM) % modNeed
  let pTrunc := P % modNeed
  let t1 := (pTrunc * bHi) % modNeed
  let t2 := (pTrunc * aHi) % modNeed
  P + (t1 - t2) * modM

private def newtonLoop (steps P m : ℕ) : ℕ :=
  match steps with
  | 0 => P
  | s + 1 =>
    if m > N then P
    else newtonLoop s (newtonStep P m) (min (2 * m) (N + 1))

private def bigP : ℕ := newtonLoop 14 1 1

/-! ### Part 3: Squarefree-GCD sieve and Euler non-power table -/

private def primes500 : List ℕ := [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499]
private def M500 : ℕ := 124846525121166472890127769845656706959834701767553316679575342375728606681436245953703527478773456698735316531921607496638484885416740029028542605893861455745313937474271661656548230159065196413238268640890

private def q2List : List (ℕ × ℕ) := [(3, 1), (5, 2), (7, 3), (11, 5), (13, 6), (17, 8), (19, 9), (23, 11), (29, 14), (31, 15), (37, 18), (41, 20), (43, 21), (47, 23), (53, 26), (59, 29), (61, 30)]
private def q3List : List (ℕ × ℕ) := [(7, 2), (13, 4), (19, 6), (31, 10), (37, 12), (43, 14), (61, 20), (67, 22), (73, 24), (79, 26)]
private def qTable : List (ℕ × List (ℕ × ℕ)) := [
  (2, [(3, 1), (5, 2), (7, 3), (11, 5), (13, 6), (17, 8), (19, 9), (23, 11), (31, 15), (47, 23)]),
  (3, [(7, 2), (13, 4), (19, 6), (31, 10), (37, 12), (43, 14), (61, 20)]),
  (5, [(11, 2), (31, 6), (41, 8), (61, 12), (101, 20)]),
  (7, [(29, 4), (43, 6), (71, 10)]),
  (11, [(23, 2), (67, 6), (89, 8), (199, 18)]),
  (13, [(53, 4), (79, 6), (131, 10)]),
  (17, [(103, 6), (137, 8)]),
  (19, [(191, 10), (229, 12), (419, 22)]),
  (23, [(47, 2), (139, 6), (277, 12)]),
  (29, [(59, 2), (233, 8), (349, 12)]),
  (31, [(311, 10), (373, 12)]),
  (37, [(149, 4), (223, 6), (593, 16)]),
  (41, [(83, 2), (739, 18)]),
  (43, [(173, 4), (431, 10), (947, 22)]),
  (47, [(283, 6), (659, 14)]),
  (53, [(107, 2), (743, 14), (1061, 20), (1697, 32)]),
  (59, [(709, 12), (827, 14)]),
  (61, [(367, 6), (733, 12)]),
  (67, [(269, 4), (1609, 24)]),
  (71, [(569, 8), (853, 12), (1279, 18)]),
  (73, [(293, 4), (439, 6)]),
  (79, [(317, 4), (1423, 18)]),
  (83, [(167, 2), (499, 6)]),
  (89, [(179, 2), (1069, 12)]),
  (97, [(389, 4), (971, 10)]),
  (101, [(607, 6), (809, 8)]),
  (103, [(619, 6), (1031, 10)]),
  (107, [(643, 6), (857, 8)]),
  (109, [(1091, 10), (2399, 22)]),
  (113, [(227, 2), (1583, 14)]),
  (127, [(509, 4), (2287, 18)]),
  (131, [(263, 2), (787, 6)]),
  (137, [(823, 6), (1097, 8)]),
  (139, [(557, 4), (1669, 12)]),
  (149, [(1193, 8), (1789, 12)]),
  (151, [(907, 6), (1511, 10)]),
  (157, [(1571, 10), (3769, 24)]),
  (163, [(653, 4), (2609, 16)]),
  (167, [(2339, 14), (5011, 30)]),
  (173, [(347, 2), (1039, 6)]),
  (179, [(359, 2), (1433, 8)]),
  (181, [(1087, 6), (1811, 10)]),
  (191, [(383, 2), (2293, 12)]),
  (193, [(773, 4), (1931, 10), (3089, 16)]),
  (197, [(3547, 18), (4729, 24)]),
  (199, [(797, 4), (2389, 12)]),
  (211, [(2111, 10), (4643, 22)]),
  (223, [(2677, 12), (6691, 30)]),
  (227, [(5449, 24), (5903, 26)]),
  (229, [(2749, 12), (5039, 22)]),
  (233, [(467, 2), (1399, 6)]),
  (239, [(479, 2), (1913, 8)]),
  (241, [(1447, 6), (2411, 10)]),
  (251, [(503, 2), (4519, 18)]),
  (257, [(1543, 6), (9767, 38)]),
  (263, [(1579, 6), (5261, 20)]),
  (269, [(2153, 8), (3229, 12)]),
  (271, [(1627, 6), (2711, 10)]),
  (277, [(1109, 4), (1663, 6)]),
  (281, [(563, 2), (3373, 12)]),
  (283, [(1699, 6), (6793, 24)]),
  (293, [(587, 2), (1759, 6)]),
  (307, [(1229, 4)]),
  (311, [(1867, 6), (3733, 12)]),
  (313, [(1879, 6), (5009, 16)]),
  (317, [(8243, 26), (9511, 30)]),
  (331, [(1987, 6)]),
  (337, [(3371, 10), (5393, 16)]),
  (347, [(2083, 6), (2777, 8)]),
  (349, [(3491, 10)]),
  (353, [(4943, 14), (14827, 42)])
]

private def noDiv (n d fuel : ℕ) : Bool :=
  match fuel with
  | 0 => true
  | f + 1 =>
    if n < d * d then true
    else if n % d == 0 then false
    else noDiv n (d + 1) f

private def isPrimeB (n : ℕ) : Bool :=
  if n < 2 then false else noDiv n 2 n

private def isStrictInc : List ℕ → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => Nat.blt a b && isStrictInc (b :: rest)

private def checkQ (val : ℕ) : List (ℕ × ℕ) → Bool
  | [] => false
  | (m, e) :: rest =>
    let r := Nat.mod val m
    if Nat.beq r 0 then checkQ val rest
    else if Nat.beq (Nat.mod (Nat.pow r e) m) 1 then checkQ val rest
    else true

private def checkTable (val : ℕ) : List (ℕ × List (ℕ × ℕ)) → Bool
  | [] => true
  | (_, ms) :: rest => checkQ val ms && checkTable val rest

private def checkVal (val : ℕ) : Bool :=
  if Nat.ble (Nat.add val 1) bound354 then
    let g := Nat.gcd val M500
    let g2 := Nat.mul g g
    if Nat.beq (Nat.mod val g2) 0 then
      let g3 := Nat.mul g2 g
      if Nat.beq (Nat.mod val g3) 0 then
        let g5 := Nat.mul g3 g2
        if Nat.beq (Nat.mod val g5) 0 then
          checkTable val qTable
        else
          checkQ val q2List && checkQ val q3List
      else
        checkQ val q2List
    else true
  else false

private def checkTreeF (fuel val idx len : ℕ) : Bool :=
  match fuel with
  | 0 => false
  | f + 1 =>
    if Nat.beq len 0 then true
    else if Nat.beq len 1 then
      if Nat.ble idx 150 then Nat.ble (Nat.add val 1) bound354 else checkVal val
    else
      let h := Nat.div len 2
      let split := Nat.pow 2 (Nat.mul B h)
      checkTreeF f (Nat.mod val split) idx h &&
        checkTreeF f (Nat.div val split) (Nat.add idx h) (Nat.sub len h)

private def checkAllAux (P : ℕ) : Bool :=
  let modAll := Nat.pow 2 (Nat.mul B (Nat.add N 1))
  Nat.beq (Nat.mod (Nat.mul P phiPos) modAll) (Nat.mod (Nat.add (Nat.mul P phiNeg) 1) modAll) &&
    checkTreeF 15 P 0 (Nat.add N 1)

private theorem checkAll_ok : checkAllAux bigP = true := by decide +kernel

private theorem M500_eq : M500 = primes500.prod := by decide +kernel

private theorem tables_valid :
    (primes500.all isPrimeB &&
     isStrictInc primes500 &&
     q2List.all (fun me => isPrimeB me.1 && Nat.beq (2 * me.2) (me.1 - 1)) &&
     q3List.all (fun me => isPrimeB me.1 && Nat.beq (3 * me.2) (me.1 - 1)) &&
     qTable.all (fun qms => qms.2.all (fun me => isPrimeB me.1 && Nat.beq (qms.1 * me.2) (me.1 - 1))) &&
     (List.range 354).all (fun q => !isPrimeB q || qTable.any (fun qms => Nat.beq qms.1 q))) = true := by
  decide +kernel

/-! ### Part 4: Soundness of `isPrimeB`, `M500`, and Euler non-power checks -/

private lemma noDiv_iff (n d fuel : ℕ) (hd : 2 ≤ d) (hfuel : n ≤ d + fuel) :
    noDiv n d fuel = true ↔ ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  induction fuel generalizing d with
  | zero =>
    simp only [noDiv, true_iff]
    intro k hdk hkk
    nlinarith
  | succ f ih =>
    unfold noDiv
    split_ifs with h1 h2
    · constructor
      · intro _ k hdk hkk
        nlinarith
      · intro _; rfl
    · constructor
      · intro hf; cases hf
      · intro hall
        have hdvd : d ∣ n := Nat.dvd_of_mod_eq_zero (by simpa using h2)
        exact absurd hdvd (hall d (le_refl d) (by omega))
    · rw [ih (d + 1) (by omega) (by omega)]
      constructor
      · intro hall k hdk hkk
        rcases eq_or_lt_of_le hdk with rfl | hlt
        · exact fun hdvd => h2 (by simp [Nat.mod_eq_zero_of_dvd hdvd])
        · exact hall k hlt hkk
      · intro hall k hdk hkk
        exact hall k (by omega) hkk

private lemma isPrimeB_iff (n : ℕ) : isPrimeB n = true ↔ Nat.Prime n := by
  unfold isPrimeB
  split_ifs with h
  · constructor
    · intro hf; cases hf
    · intro hp; have := hp.two_le; omega
  · rw [noDiv_iff n 2 n (by omega) (by omega)]
    constructor
    · intro hall
      rw [Nat.prime_def_lt']
      refine ⟨by omega, fun m hm hmn hdvd => ?_⟩
      by_cases hsq : m * m ≤ n
      · exact hall m hm hsq hdvd
      · obtain ⟨q, hq⟩ := hdvd
        have hq2 : 2 ≤ q := by
          rcases eq_or_lt_of_le (Nat.zero_le q) with rfl | hq0
          · omega
          · rcases eq_or_lt_of_le (Nat.succ_le_of_lt hq0) with rfl | hq1
            · simp at hq; omega
            · exact hq1
        have hqsq : q * q ≤ n := by nlinarith
        exact hall q hq2 hqsq ⟨m, by rw [mul_comm]; exact hq⟩
    · intro hp k hk hkk hdvd
      rcases hp.eq_one_or_self_of_dvd k hdvd with rfl | rfl
      · omega
      · nlinarith

private lemma isStrictInc_lt : ∀ (l : List ℕ), isStrictInc l = true → ∀ a b,
    l = a :: b :: l.tail.tail → a < b := by
  intro l h a b heq
  rw [heq] at h
  simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
  exact h.1

private lemma isStrictInc_head_lt_mem : ∀ (a : ℕ) (l : List ℕ),
    isStrictInc (a :: l) = true → ∀ x ∈ l, a < x := by
  intro a l
  induction l generalizing a with
  | nil => intro _ x hx; cases hx
  | cons b t ih =>
    intro h x hx
    simp only [isStrictInc, Bool.and_eq_true, Nat.blt_eq] at h
    rcases List.mem_cons.mp hx with rfl | hxt
    · exact h.1
    · exact lt_trans h.1 (ih b h.2 x hxt)

private lemma isStrictInc_nodup : ∀ (l : List ℕ), isStrictInc l = true → l.Nodup := by
  intro l
  induction l with
  | nil => intro _; exact List.nodup_nil
  | cons a t ih =>
    intro h
    rw [List.nodup_cons]
    refine ⟨?_, ih ?_⟩
    · intro ha
      exact lt_irrefl a (isStrictInc_head_lt_mem a t h a ha)
    · cases t with
      | nil => rfl
      | cons b t' =>
        simp only [isStrictInc, Bool.and_eq_true] at h
        exact h.2

private lemma prime_dvd_list_prod {p : ℕ} (hp : Nat.Prime p) :
    ∀ (l : List ℕ), p ∣ l.prod → ∃ q ∈ l, p ∣ q := by
  intro l
  induction l with
  | nil =>
    intro h
    simp only [List.prod_nil] at h
    exact absurd (Nat.le_of_dvd (by omega) h) (by have := hp.two_le; omega)
  | cons a t ih =>
    intro h
    rw [List.prod_cons] at h
    rcases hp.dvd_mul.mp h with ha | ht
    · exact ⟨a, List.mem_cons_self .., ha⟩
    · obtain ⟨q, hqt, hpq⟩ := ih ht
      exact ⟨q, List.mem_cons_of_mem a hqt, hpq⟩

private lemma squarefree_prod_primes : ∀ (l : List ℕ),
    l.Nodup → (∀ p ∈ l, Nat.Prime p) → Squarefree l.prod := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons p t ih =>
    intro hnd hp
    rw [List.nodup_cons] at hnd
    rw [List.prod_cons]
    have hpp : Nat.Prime p := hp p (List.mem_cons_self ..)
    have hsqt : Squarefree t.prod := ih hnd.2 (fun q hq => hp q (List.mem_cons_of_mem p hq))
    have hcop : Nat.Coprime p t.prod := by
      refine hpp.coprime_iff_not_dvd.mpr ?_
      intro hdvd
      obtain ⟨q, hqt, hpq⟩ := prime_dvd_list_prod hpp t hdvd
      have hqp : Nat.Prime q := hp q (List.mem_cons_of_mem p hqt)
      rcases hqp.eq_one_or_self_of_dvd p hpq with h1 | rfl
      · exact hpp.ne_one h1
      · exact hnd.1 hqt
    exact (Nat.squarefree_mul hcop).mpr ⟨hpp.squarefree, hsqt⟩

private lemma squarefree_M500 : Squarefree M500 := by
  rw [M500_eq]
  have hv := tables_valid
  simp only [Bool.and_eq_true] at hv
  refine squarefree_prod_primes primes500 (isStrictInc_nodup primes500 hv.1.1.1.1.2) ?_
  intro p hp
  exact (isPrimeB_iff p).mp (List.all_eq_true.mp hv.1.1.1.1.1 p hp)

private lemma gcd_pow_dvd_of_eq_pow {M a y q : ℕ} (hM : Squarefree M) (hy : 1 < y)
    (ha : a = y ^ q) : (Nat.gcd a M) ^ q ∣ a := by
  rw [ha]
  refine pow_dvd_pow_of_dvd ?_ q
  set g := Nat.gcd (y ^ q) M
  have hgM : g ∣ M := Nat.gcd_dvd_right _ _
  have hga : g ∣ y ^ q := Nat.gcd_dvd_left _ _
  have hsqg : Squarefree g := hM.squarefree_of_dvd hgM
  have hg0 : g ≠ 0 := hsqg.ne_zero
  have hy0 : y ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hg0 hy0]
  intro p
  by_cases hpg : p ∣ g
  · by_cases hp : Nat.Prime p
    · have hfac_g : g.factorization p ≤ 1 := by
        by_contra hlt
        push Not at hlt
        have hp2 : p ^ 2 ∣ g := by
          rw [hp.pow_dvd_iff_le_factorization hg0]
          omega
        exact hp.ne_one (Nat.isUnit_iff.mp (hsqg p (by simpa [sq] using hp2)))
      have hpy : p ∣ y := hp.dvd_of_dvd_pow (dvd_trans hpg hga)
      have hfac_y : 1 ≤ y.factorization p := by
        rw [← hp.pow_dvd_iff_le_factorization hy0, pow_one]
        exact hpy
      omega
    · rw [Nat.factorization_eq_zero_of_not_prime g hp]
      exact Nat.zero_le _
  · rw [Nat.factorization_eq_zero_of_not_dvd hpg]
    exact Nat.zero_le _

private lemma euler_criterion_ne_pow {a y q m e : ℕ} (hm : Nat.Prime m) (he : q * e = m - 1)
    (hr0 : a % m ≠ 0) (hpow : (a % m) ^ e % m ≠ 1) : a ≠ y ^ q := by
  intro ha
  have hndvd_a : ¬ m ∣ a := fun h => hr0 (Nat.mod_eq_zero_of_dvd h)
  have hndvd_y : ¬ m ∣ y := by
    intro hmy
    apply hndvd_a
    rw [ha]
    have hq0 : q ≠ 0 := by
      intro hq0
      rw [hq0, zero_mul] at he
      have := hm.two_le
      omega
    exact dvd_pow hmy hq0
  have hcop : Nat.Coprime y m := (hm.coprime_iff_not_dvd.mpr hndvd_y).symm
  have hflt : y ^ (m - 1) ≡ 1 [MOD m] := by
    simpa [Nat.totient_prime hm] using Nat.ModEq.pow_totient hcop
  have hmod : (a % m) ^ e ≡ 1 [MOD m] := by
    calc (a % m) ^ e ≡ a ^ e [MOD m] := (Nat.mod_modEq a m).pow e
    _ = (y ^ q) ^ e := by rw [ha]
    _ = y ^ (q * e) := by rw [← pow_mul]
    _ = y ^ (m - 1) := by rw [he]
    _ ≡ 1 [MOD m] := hflt
  have hm1 : 1 % m = 1 := Nat.mod_eq_of_lt hm.one_lt
  exact hpow (by rw [Nat.ModEq, hm1] at hmod; exact hmod)

private lemma checkQ_sound (a q : ℕ) : ∀ (ms : List (ℕ × ℕ)),
    (∀ me ∈ ms, Nat.Prime me.1 ∧ q * me.2 = me.1 - 1) →
    checkQ a ms = true → ∀ y, a ≠ y ^ q := by
  intro ms
  induction ms with
  | nil => intro _ h; cases h
  | cons me rest ih =>
    intro hvalid hchk y
    rcases me with ⟨m, e⟩
    have hme := hvalid (m, e) (List.mem_cons_self ..)
    unfold checkQ at hchk
    dsimp only at hchk
    by_cases hr0 : Nat.beq (Nat.mod a m) 0 = true
    · rw [if_pos hr0] at hchk
      exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hchk y
    · rw [if_neg hr0] at hchk
      by_cases hp1 : Nat.beq (Nat.mod (Nat.pow (Nat.mod a m) e) m) 1 = true
      · rw [if_pos hp1] at hchk
        exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hchk y
      · have hr0' : a % m ≠ 0 := by
          intro h; exact hr0 (Nat.beq_eq.mpr h)
        have hp1' : (a % m) ^ e % m ≠ 1 := by
          intro h; exact hp1 (Nat.beq_eq.mpr h)
        exact euler_criterion_ne_pow hme.1 hme.2 hr0' hp1'

private lemma checkTable_sound (a q : ℕ) : ∀ (tbl : List (ℕ × List (ℕ × ℕ))),
    (∀ qms ∈ tbl, ∀ me ∈ qms.2, Nat.Prime me.1 ∧ qms.1 * me.2 = me.1 - 1) →
    checkTable a tbl = true →
    (∃ ms, (q, ms) ∈ tbl) → ∀ y, a ≠ y ^ q := by
  intro tbl
  induction tbl with
  | nil => intro _ _ ⟨ms, h⟩; cases h
  | cons qms rest ih =>
    intro hvalid hchk ⟨ms, hmem⟩ y
    rcases qms with ⟨q', ms'⟩
    unfold checkTable at hchk
    simp only [Bool.and_eq_true] at hchk
    rcases List.mem_cons.mp hmem with heq | hrest
    · cases heq
      exact checkQ_sound a q ms (hvalid (q, ms) (List.mem_cons_self ..)) hchk.1 y
    · exact ih (fun x hx => hvalid x (List.mem_cons_of_mem _ hx)) hchk.2 ⟨ms, hrest⟩ y

private lemma checkVal_sound {a y q : ℕ} (hchk : checkVal a = true)
    (hq : Nat.Prime q) (hy : 1 < y) : a ≠ y ^ q := by
  have hv := tables_valid
  simp only [Bool.and_eq_true] at hv
  have hq2_valid : ∀ me ∈ q2List, Nat.Prime me.1 ∧ 2 * me.2 = me.1 - 1 := by
    intro me hme
    have h := List.all_eq_true.mp hv.1.1.1.2 me hme
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨(isPrimeB_iff me.1).mp h.1, h.2⟩
  have hq3_valid : ∀ me ∈ q3List, Nat.Prime me.1 ∧ 3 * me.2 = me.1 - 1 := by
    intro me hme
    have h := List.all_eq_true.mp hv.1.1.2 me hme
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨(isPrimeB_iff me.1).mp h.1, h.2⟩
  have htbl_valid : ∀ qms ∈ qTable, ∀ me ∈ qms.2, Nat.Prime me.1 ∧ qms.1 * me.2 = me.1 - 1 := by
    intro qms hqms me hme
    have h := List.all_eq_true.mp (List.all_eq_true.mp hv.1.2 qms hqms) me hme
    simp only [Bool.and_eq_true, Nat.beq_eq] at h
    exact ⟨(isPrimeB_iff me.1).mp h.1, h.2⟩
  unfold checkVal at hchk
  by_cases hlt : Nat.ble (Nat.add a 1) bound354 = true
  · rw [if_pos hlt] at hchk
    dsimp only at hchk
    by_cases h2 : Nat.beq (Nat.mod a (Nat.mul (Nat.gcd a M500) (Nat.gcd a M500))) 0 = true
    · rw [if_pos h2] at hchk
      by_cases h3 : Nat.beq (Nat.mod a (Nat.mul (Nat.mul (Nat.gcd a M500) (Nat.gcd a M500)) (Nat.gcd a M500))) 0 = true
      · rw [if_pos h3] at hchk
        by_cases h5 : Nat.beq (Nat.mod a (Nat.mul (Nat.mul (Nat.mul (Nat.gcd a M500) (Nat.gcd a M500)) (Nat.gcd a M500)) (Nat.mul (Nat.gcd a M500) (Nat.gcd a M500)))) 0 = true
        · rw [if_pos h5] at hchk
          by_cases hqlt : q < 354
          · have hcov := List.all_eq_true.mp hv.2 q (List.mem_range.mpr hqlt)
            have hqp : isPrimeB q = true := (isPrimeB_iff q).mpr hq
            simp only [hqp, Bool.not_true, Bool.false_or, List.any_eq_true, Nat.beq_eq] at hcov
            obtain ⟨⟨q', ms⟩, hmem, hqeq⟩ := hcov
            subst hqeq
            exact checkTable_sound a q' qTable htbl_valid hchk ⟨ms, hmem⟩ y
          · intro ha
            have ha_lt : a < 2 ^ 354 := by
              rw [← bound354_eq]
              have hle : a + 1 ≤ bound354 := Nat.ble_eq.mp hlt
              omega
            have hpow_ge : 2 ^ 354 ≤ y ^ q :=
              le_trans (Nat.pow_le_pow_right (by omega) (by omega)) (Nat.pow_le_pow_left (by omega) q)
            omega
        · rw [if_neg h5] at hchk
          simp only [Bool.and_eq_true] at hchk
          intro ha
          have hgdvd := gcd_pow_dvd_of_eq_pow squarefree_M500 hy ha
          have hq2 := hq.two_le
          by_cases hq5 : 5 ≤ q
          · have hg5 : (Nat.gcd a M500) ^ 5 ∣ a := dvd_trans (pow_dvd_pow _ hq5) hgdvd
            have hmod0 : a % (Nat.gcd a M500 * Nat.gcd a M500 * Nat.gcd a M500 * (Nat.gcd a M500 * Nat.gcd a M500)) = 0 := by
              have heq : (Nat.gcd a M500) ^ 5 =
                  Nat.gcd a M500 * Nat.gcd a M500 * Nat.gcd a M500 * (Nat.gcd a M500 * Nat.gcd a M500) := by ring
              rw [← heq]
              exact Nat.mod_eq_zero_of_dvd hg5
            exact h5 (Nat.beq_eq.mpr hmod0)
          · have hq23 : q = 2 ∨ q = 3 := by
              have hne4 : q ≠ 4 := by intro h; rw [h] at hq; exact absurd hq (by decide)
              omega
            rcases hq23 with rfl | rfl
            · exact checkQ_sound a 2 q2List hq2_valid hchk.1 y ha
            · exact checkQ_sound a 3 q3List hq3_valid hchk.2 y ha
      · rw [if_neg h3] at hchk
        intro ha
        have hgdvd := gcd_pow_dvd_of_eq_pow squarefree_M500 hy ha
        have hq2 := hq.two_le
        by_cases hq3 : 3 ≤ q
        · have hg3 : (Nat.gcd a M500) ^ 3 ∣ a := dvd_trans (pow_dvd_pow _ hq3) hgdvd
          have hmod0 : a % (Nat.gcd a M500 * Nat.gcd a M500 * Nat.gcd a M500) = 0 := by
            have heq : (Nat.gcd a M500) ^ 3 = Nat.gcd a M500 * Nat.gcd a M500 * Nat.gcd a M500 := by ring
            rw [← heq]
            exact Nat.mod_eq_zero_of_dvd hg3
          exact h3 (Nat.beq_eq.mpr hmod0)
        · have rfl_q : q = 2 := by omega
          subst rfl_q
          exact checkQ_sound a 2 q2List hq2_valid hchk y ha
    · rw [if_neg h2] at hchk
      intro ha
      have hgdvd := gcd_pow_dvd_of_eq_pow squarefree_M500 hy ha
      have hg2 : (Nat.gcd a M500) ^ 2 ∣ a := dvd_trans (pow_dvd_pow _ hq.two_le) hgdvd
      have hmod0 : a % (Nat.gcd a M500 * Nat.gcd a M500) = 0 := by
        have heq : (Nat.gcd a M500) ^ 2 = Nat.gcd a M500 * Nat.gcd a M500 := by ring
        rw [← heq]
        exact Nat.mod_eq_zero_of_dvd hg2
      exact h2 (Nat.beq_eq.mpr hmod0)
  · rw [if_neg hlt] at hchk
    cases hchk

/-! ### Part 5: Kronecker limb extraction and polynomial-identity soundness -/

private def limb (x n : ℕ) : ℕ := (x / base ^ n) % base

private lemma base_pos : 0 < base := Nat.pow_pos (by omega)

private lemma base_pow_eq (n : ℕ) : base ^ n = 2 ^ (B * n) := by
  simp [base, ← pow_mul]

private lemma limb_mod_pow (x h j : ℕ) (hj : j < h) :
    limb (x % 2 ^ (B * h)) j = limb x j := by
  unfold limb
  rw [base_pow_eq]
  have hsplit : 2 ^ (B * h) = 2 ^ (B * j) * (base * 2 ^ (B * (h - j - 1))) := by
    have h1 : B * h = B * j + B + B * (h - j - 1) := by
      have : h = j + 1 + (h - j - 1) := by omega
      calc B * h = B * (j + 1 + (h - j - 1)) := by rw [← this]
      _ = B * j + B + B * (h - j - 1) := by ring
    rw [h1, pow_add, pow_add, base, mul_assoc]
  rw [hsplit]
  have h1 : x % (2 ^ (B * j) * (base * 2 ^ (B * (h - j - 1)))) / 2 ^ (B * j) =
      (x / 2 ^ (B * j)) % (base * 2 ^ (B * (h - j - 1))) := by
    rw [Nat.mod_mul_right_div_self]
  rw [h1, Nat.mod_mul_right_mod]

private lemma limb_div_pow (x h j : ℕ) :
    limb (x / 2 ^ (B * h)) j = limb x (h + j) := by
  unfold limb
  rw [base_pow_eq, base_pow_eq, Nat.div_div_eq_div_mul, ← pow_add, ← mul_add]

private lemma checkTreeF_sound : ∀ (fuel val idx len : ℕ),
    checkTreeF fuel val idx len = true →
    ∀ j < len, limb val j < bound354 ∧ (150 < idx + j → checkVal (limb val j) = true) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ h; cases h
  | succ f ih =>
    intro val idx len hchk j hj
    unfold checkTreeF at hchk
    by_cases h0 : Nat.beq len 0 = true
    · have : len = 0 := Nat.beq_eq.mp h0; omega
    · rw [if_neg h0] at hchk
      by_cases h1 : Nat.beq len 1 = true
      · rw [if_pos h1] at hchk
        have hlen1 : len = 1 := Nat.beq_eq.mp h1
        have hj0 : j = 0 := by omega
        subst hj0
        have hval_lt : val < bound354 := by
          by_cases hidx : Nat.ble idx 150 = true
          · rw [if_pos hidx] at hchk
            have hle : val + 1 ≤ bound354 := Nat.ble_eq.mp hchk
            omega
          · rw [if_neg hidx] at hchk
            unfold checkVal at hchk
            by_cases hlt : Nat.ble (Nat.add val 1) bound354 = true
            · have hle : val + 1 ≤ bound354 := Nat.ble_eq.mp hlt
              omega
            · rw [if_neg hlt] at hchk; cases hchk
        have hlimb0 : limb val 0 = val := by
          unfold limb
          rw [pow_zero, Nat.div_one, Nat.mod_eq_of_lt]
          have : bound354 < base := by
            rw [bound354_eq, base]
            exact Nat.pow_lt_pow_right (by omega) (by decide)
          omega
        rw [hlimb0]
        refine ⟨hval_lt, fun hgt => ?_⟩
        have hidx : ¬ (Nat.ble idx 150 = true) := by
          rw [Nat.ble_eq]; omega
        rw [if_neg hidx] at hchk
        exact hchk
      · rw [if_neg h1] at hchk
        simp only [Bool.and_eq_true] at hchk
        set h := Nat.div len 2
        by_cases hjh : j < h
        · have hrec := ih (val % 2 ^ (B * h)) idx h hchk.1 j hjh
          simpa [limb_mod_pow val h j hjh] using hrec
        · have hjh' : j - h < len - h := by omega
          have hrec := ih (val / 2 ^ (B * h)) (idx + h) (len - h) hchk.2 (j - h) hjh'
          have hadd1 : h + (j - h) = j := by omega
          have hadd2 : idx + h + (j - h) = idx + j := by omega
          simpa [limb_div_pow, hadd1, hadd2] using hrec

private lemma sum_digits_lt {b : ℕ} (hb : 0 < b) (M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < M, f i < b) :
    ∑ i ∈ Finset.range M, f i * b ^ i < b ^ M := by
  induction M with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun i hi => hf i (Nat.lt_succ_of_lt hi))
    have h2 : f m < b := hf m (Nat.lt_succ_self m)
    have h3 : (f m + 1) * b ^ m ≤ b * b ^ m := Nat.mul_le_mul_right _ h2
    linarith [show (f m + 1) * b ^ m = f m * b ^ m + b ^ m by ring,
              show b * b ^ m = b ^ m * b by ring]

private lemma sum_digits_limb {b : ℕ} (hb : 0 < b) (M : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < M, f i < b) :
    ∀ n < M, (∑ i ∈ Finset.range M, f i * b ^ i) / b ^ n % b = f n := by
  intro n hn
  have hsplit : ∑ i ∈ Finset.range M, f i * b ^ i =
      (∑ i ∈ Finset.range n, f i * b ^ i) +
      f n * b ^ n +
      b ^ (n + 1) * (∑ j ∈ Finset.range (M - n - 1), f (n + 1 + j) * b ^ j) := by
    have hM : M = n + 1 + (M - n - 1) := by omega
    conv_lhs => rw [hM, Finset.sum_range_add, Finset.sum_range_succ]
    rw [Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [hsplit]
  set lo := ∑ i ∈ Finset.range n, f i * b ^ i
  set hi := ∑ j ∈ Finset.range (M - n - 1), f (n + 1 + j) * b ^ j
  have hlo : lo < b ^ n := sum_digits_lt hb n f (fun i hi' => hf i (lt_trans hi' hn))
  have hbn : 0 < b ^ n := Nat.pow_pos hb
  have hre : lo + f n * b ^ n + b ^ (n + 1) * hi = lo + b ^ n * (f n + b * hi) := by
    rw [pow_succ]; ring
  rw [hre, Nat.add_mul_div_left _ _ hbn, Nat.div_eq_of_lt hlo, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf n hn)]

private lemma mod_base_pow_eq_sum_limb (x M : ℕ) :
    x % base ^ M = ∑ i ∈ Finset.range M, limb x i * base ^ i := by
  induction M with
  | zero => simp [Nat.mod_one]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, pow_succ]
    have h1 : x % (base ^ m * base) = x % base ^ m + base ^ m * ((x / base ^ m) % base) := by
      rw [Nat.mod_mul]
    rw [h1, limb, mul_comm (base ^ m)]

private lemma sum_mul_mod_pow {b M : ℕ} (c d : ℕ → ℕ) :
    ((∑ i ∈ Finset.range M, c i * b ^ i) * (∑ j ∈ Finset.range M, d j * b ^ j)) % b ^ M =
      (∑ n ∈ Finset.range M, (∑ i ∈ Finset.range (n + 1), c i * d (n - i)) * b ^ n) % b ^ M := by
  rw [Finset.sum_mul]
  have h1 : ∑ i ∈ Finset.range M, c i * b ^ i * ∑ j ∈ Finset.range M, d j * b ^ j =
      ∑ p ∈ Finset.range M ×ˢ Finset.range M, c p.1 * d p.2 * b ^ (p.1 + p.2) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_add]; ring
  rw [h1]
  have hsplit := Finset.sum_filter_add_sum_filter_not (Finset.range M ×ˢ Finset.range M)
    (fun p : ℕ × ℕ => p.1 + p.2 < M) (fun p => c p.1 * d p.2 * b ^ (p.1 + p.2))
  rw [← hsplit]
  have hdvd : b ^ M ∣ ∑ p ∈ (Finset.range M ×ˢ Finset.range M).filter (fun p => ¬ p.1 + p.2 < M),
      c p.1 * d p.2 * b ^ (p.1 + p.2) := by
    refine Finset.dvd_sum fun p hp => ?_
    have hge : M ≤ p.1 + p.2 := by
      have := (Finset.mem_filter.mp hp).2; omega
    exact dvd_mul_of_dvd_right (Nat.pow_dvd_pow b hge) _
  obtain ⟨K, hK⟩ := hdvd
  rw [hK, Nat.add_mul_mod_self_left]
  congr 1
  -- Bijection between {(i, j) | i + j < M} and {(n, i) | n < M, i ≤ n}
  have hdist : ∑ n ∈ Finset.range M, (∑ i ∈ Finset.range (n + 1), c i * d (n - i)) * b ^ n =
      ∑ n ∈ Finset.range M, ∑ i ∈ Finset.range (n + 1), c i * d (n - i) * b ^ n := by
    refine Finset.sum_congr rfl fun n _ => Finset.sum_mul ..
  rw [hdist, Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 + p.2, p.1⟩) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_sigma, Finset.mem_range]
    omega
  · intro p1 hp1 p2 hp2 heq
    have h1' : p1.1 + p1.2 = p2.1 + p2.2 := congrArg Sigma.fst heq
    have h2' : p1.1 = p2.1 := by
      have := Sigma.mk.inj_iff.mp heq
      exact eq_of_heq this.2
    ext <;> omega
  · intro s hs
    simp only [Finset.mem_sigma, Finset.mem_range] at hs
    refine ⟨(s.2, s.1 - s.2), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      omega
    · refine Sigma.ext (by dsimp; omega) (by simp)
  · intro p hp
    dsimp only
    have : p.1 + p.2 - p.1 = p.2 := by omega
    rw [this]

/-! ### Part 6: Relating `phiPos`, `phiNeg` to `PowerSeries.pentagonalSeries ℤ` -/

private lemma pentagonal_nat (k : ℕ) : pentagonal (k : ℤ) = g1 k := by
  unfold g1
  have h := two_mul_natCast_pentagonal (k : ℤ)
  rcases eq_or_lt_of_le (Nat.zero_le k) with rfl | hk
  · simp [pentagonal]
  · have hle : 1 ≤ 3 * k := by omega
    have hZ : (2 * pentagonal (k : ℤ) : ℤ) = ((k * (3 * k - 1) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hle]
      exact h
    have hN : 2 * pentagonal (k : ℤ) = k * (3 * k - 1) := by exact_mod_cast hZ
    omega

private lemma pentagonal_neg_nat (k : ℕ) : pentagonal (-(k : ℤ)) = g2 k := by
  unfold g2
  have h := two_mul_natCast_pentagonal_neg (k : ℤ)
  have hN : 2 * pentagonal (-(k : ℤ)) = k * (3 * k + 1) := by exact_mod_cast h
  omega

private lemma pentagonal_le_10000_bound (z : ℤ) (hz : pentagonal z ≤ N) :
    -81 ≤ z ∧ z ≤ 81 := by
  by_contra h
  have habs : 82 ≤ z.natAbs := by omega
  rcases le_or_gt 0 z with hz0 | hz0
  · have hz_eq : z = (z.natAbs : ℤ) := by omega
    rw [hz_eq, pentagonal_nat] at hz
    unfold g1 N at hz
    have : 82 * (3 * 82 - 1) ≤ z.natAbs * (3 * z.natAbs - 1) :=
      Nat.mul_le_mul habs (by omega)
    omega
  · have hz_eq : z = -(z.natAbs : ℤ) := by omega
    rw [hz_eq, pentagonal_neg_nat] at hz
    unfold g2 N at hz
    have : 82 * (3 * 82 + 1) ≤ z.natAbs * (3 * z.natAbs + 1) :=
      Nat.mul_le_mul habs (by omega)
    omega

private lemma pentagonal_le_10000_of_Icc (z : ℤ) (hz : z ∈ Finset.Icc (-81 : ℤ) 81) :
    pentagonal z ≤ N := by
  simp only [Finset.mem_Icc] at hz
  have habs : z.natAbs ≤ 81 := by omega
  rcases le_or_gt 0 z with hz0 | hz0
  · have hz_eq : z = (z.natAbs : ℤ) := by omega
    rw [hz_eq, pentagonal_nat]
    unfold g1 N
    have : z.natAbs * (3 * z.natAbs - 1) ≤ 81 * (3 * 81 - 1) :=
      Nat.mul_le_mul habs (by omega)
    omega
  · have hz_eq : z = -(z.natAbs : ℤ) := by omega
    rw [hz_eq, pentagonal_neg_nat]
    unfold g2 N
    have : z.natAbs * (3 * z.natAbs + 1) ≤ 81 * (3 * 81 + 1) :=
      Nat.mul_le_mul habs (by omega)
    omega

private noncomputable def dPos (m : ℕ) : ℕ :=
  if (PowerSeries.pentagonalSeries ℤ).coeff m = 1 then 1 else 0

private noncomputable def dNeg (m : ℕ) : ℕ :=
  if (PowerSeries.pentagonalSeries ℤ).coeff m = -1 then 1 else 0

private lemma negOnePow_of_even {z : ℤ} (h : Even z) : (z.negOnePow : ℤ) = 1 := by
  rw [Int.negOnePow_even z h]; rfl

private lemma negOnePow_of_odd {z : ℤ} (h : Odd z) : (z.negOnePow : ℤ) = -1 := by
  rw [Int.negOnePow_odd z h]; rfl

private lemma coeff_pentagonal_eq_sub (m : ℕ) :
    (PowerSeries.pentagonalSeries ℤ).coeff m = (dPos m : ℤ) - (dNeg m : ℤ) := by
  unfold dPos dNeg
  by_cases hm : m ∈ Set.range pentagonal
  · obtain ⟨z, rfl⟩ := hm
    rw [PowerSeries.coeff_pentagonalSeries_pentagonal]
    rcases Int.even_or_odd z with hev | hodd
    · rw [negOnePow_of_even hev]; simp
    · rw [negOnePow_of_odd hodd]; simp
  · rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hm]; simp

private lemma buildPhi_eq (k : ℕ) :
    ∀ pos neg : ℕ,
      ((buildPhi k pos neg).1 =
        pos + ∑ j ∈ Finset.Icc 1 k,
          if Even j then base ^ g1 j + base ^ g2 j else 0) ∧
      ((buildPhi k pos neg).2 =
        neg + ∑ j ∈ Finset.Icc 1 k,
          if Odd j then base ^ g1 j + base ^ g2 j else 0) := by
  induction k with
  | zero =>
    intro pos neg
    simp [buildPhi]
  | succ k ih =>
    intro pos neg
    unfold buildPhi
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp
    have hpow1 : Nat.pow 2 (B * g1 (k + 1)) = base ^ g1 (k + 1) := (base_pow_eq _).symm
    have hpow2 : Nat.pow 2 (B * g2 (k + 1)) = base ^ g2 (k + 1) := (base_pow_eq _).symm
    split_ifs with hev
    · have hev' : Even (k + 1) := Nat.even_iff.mpr (by simpa using hev)
      have hodd' : ¬ Odd (k + 1) := Nat.not_odd_iff_even.mpr hev'
      obtain ⟨h1, h2⟩ := ih (pos + (Nat.pow 2 (B * g1 (k + 1)) + Nat.pow 2 (B * g2 (k + 1)))) neg
      rw [h1, h2, hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
          if_pos hev', if_neg hodd', hpow1, hpow2]
      constructor <;> ring
    · have hodd' : Odd (k + 1) := Nat.odd_iff.mpr (by
        have hne : (k + 1) % 2 ≠ 0 := by simpa using hev
        omega)
      have hev' : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr hodd'
      obtain ⟨h1, h2⟩ := ih pos (neg + (Nat.pow 2 (B * g1 (k + 1)) + Nat.pow 2 (B * g2 (k + 1))))
      rw [h1, h2, hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
          if_neg hev', if_pos hodd', hpow1, hpow2]
      constructor <;> ring

private lemma phiPos_eq_sum :
    phiPos = ∑ m ∈ Finset.range (N + 1), dPos m * base ^ m := by
  have hbuild := (buildPhi_eq 81 1 0).1
  change phiPos = 1 + ∑ j ∈ Finset.Icc 1 81, if Even j then base ^ g1 j + base ^ g2 j else 0 at hbuild
  rw [hbuild]
  have h1 : ∑ m ∈ Finset.range (N + 1), dPos m * base ^ m =
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m => (PowerSeries.pentagonalSeries ℤ).coeff m = 1),
        base ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold dPos; split_ifs <;> simp
  rw [h1]
  have h2 : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => (PowerSeries.pentagonalSeries ℤ).coeff m = 1),
        base ^ m =
      ∑ z ∈ (Finset.Icc (-81 : ℤ) 81).filter Even, base ^ (pentagonal z) := by
    symm
    refine Finset.sum_bij (fun z _ => pentagonal z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (pentagonal_le_10000_of_Icc z hz.1)), ?_⟩
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, negOnePow_of_even hz.2]
      rfl
    · intro z1 _ z2 _ heq
      exact pentagonal_injective heq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hmem : m ∈ Set.range pentagonal := by
        by_contra hnot
        rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot] at hm
        have := hm.2; omega
      obtain ⟨z, rfl⟩ := hmem
      refine ⟨z, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨pentagonal_le_10000_bound z (Nat.lt_succ_iff.mp hm.1), ?_⟩
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal] at hm
      rcases Int.even_or_odd z with hev | hodd
      · exact hev
      · rw [negOnePow_of_odd hodd] at hm
        exact absurd hm.2 (by norm_num)
    · intro _ _; rfl
  rw [h2]
  -- Split Icc (-81) 81 into 0 and ±j for j ∈ Icc 1 81
  have hsplit : (Finset.Icc (-81 : ℤ) 81).filter Even =
      insert (0 : ℤ)
        (((Finset.Icc 1 81).filter Even).image (fun j : ℕ => (j : ℤ)) ∪
         ((Finset.Icc 1 81).filter Even).image (fun j : ℕ => -(j : ℤ))) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_union,
               Finset.mem_image]
    constructor
    · rintro ⟨⟨hl, hr⟩, hev⟩
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · right; right
        refine ⟨z.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rcases hev with ⟨r, hr'⟩
        exact ⟨r.natAbs, by omega⟩
      · left; rfl
      · right; left
        refine ⟨z.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rcases hev with ⟨r, hr'⟩
        exact ⟨r.natAbs, by omega⟩
    · rintro (rfl | ⟨j, ⟨⟨h1j, h2j⟩, ⟨r, rfl⟩⟩, rfl⟩ | ⟨j, ⟨⟨h1j, h2j⟩, ⟨r, rfl⟩⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨0, rfl⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨(r : ℤ), by push_cast; ring⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨-(r : ℤ), by push_cast; ring⟩⟩
  rw [hsplit]
  have h0_not : (0 : ℤ) ∉ ((Finset.Icc 1 81).filter Even).image (fun j : ℕ => (j : ℤ)) ∪
      ((Finset.Icc 1 81).filter Even).image (fun j : ℕ => -(j : ℤ)) := by
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    rintro (⟨j, ⟨⟨h1j, _⟩, _⟩, hj0⟩ | ⟨j, ⟨⟨h1j, _⟩, _⟩, hj0⟩) <;> omega
  have hdisj : Disjoint (((Finset.Icc 1 81).filter Even).image (fun j : ℕ => (j : ℤ)))
      (((Finset.Icc 1 81).filter Even).image (fun j : ℕ => -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z h1z h2z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at h1z h2z
    obtain ⟨j1, ⟨⟨h1j, _⟩, _⟩, rfl⟩ := h1z
    obtain ⟨j2, ⟨⟨h2j, _⟩, _⟩, hneg⟩ := h2z
    omega
  rw [Finset.sum_insert h0_not, Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_filter]
  have hp0 : pentagonal (0 : ℤ) = 0 := rfl
  rw [hp0, pow_zero]
  apply congrArg (1 + ·)
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pentagonal_nat, pentagonal_neg_nat]

private lemma phiNeg_eq_sum :
    phiNeg = ∑ m ∈ Finset.range (N + 1), dNeg m * base ^ m := by
  have hbuild := (buildPhi_eq 81 1 0).2
  change phiNeg = 0 + ∑ j ∈ Finset.Icc 1 81, if Odd j then base ^ g1 j + base ^ g2 j else 0 at hbuild
  rw [hbuild, zero_add]
  have h1 : ∑ m ∈ Finset.range (N + 1), dNeg m * base ^ m =
      ∑ m ∈ (Finset.range (N + 1)).filter (fun m => (PowerSeries.pentagonalSeries ℤ).coeff m = -1),
        base ^ m := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold dNeg; split_ifs <;> simp
  rw [h1]
  have h2 : ∑ m ∈ (Finset.range (N + 1)).filter (fun m => (PowerSeries.pentagonalSeries ℤ).coeff m = -1),
        base ^ m =
      ∑ z ∈ (Finset.Icc (-81 : ℤ) 81).filter Odd, base ^ (pentagonal z) := by
    symm
    refine Finset.sum_bij (fun z _ => pentagonal z) ?_ ?_ ?_ ?_
    · intro z hz
      simp only [Finset.mem_filter] at hz ⊢
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (pentagonal_le_10000_of_Icc z hz.1)), ?_⟩
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal, negOnePow_of_odd hz.2]
      rfl
    · intro z1 _ z2 _ heq
      exact pentagonal_injective heq
    · intro m hm
      simp only [Finset.mem_filter, Finset.mem_range] at hm
      have hmem : m ∈ Set.range pentagonal := by
        by_contra hnot
        rw [PowerSeries.coeff_pentagonalSeries_eq_zero ℤ hnot] at hm
        have := hm.2; omega
      obtain ⟨z, rfl⟩ := hmem
      refine ⟨z, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨pentagonal_le_10000_bound z (Nat.lt_succ_iff.mp hm.1), ?_⟩
      rw [PowerSeries.coeff_pentagonalSeries_pentagonal] at hm
      rcases Int.even_or_odd z with hev | hodd
      · rw [negOnePow_of_even hev] at hm
        exact absurd hm.2 (by norm_num)
      · exact hodd
    · intro _ _; rfl
  rw [h2]
  have hsplit : (Finset.Icc (-81 : ℤ) 81).filter Odd =
      (((Finset.Icc 1 81).filter Odd).image (fun j : ℕ => (j : ℤ)) ∪
       ((Finset.Icc 1 81).filter Odd).image (fun j : ℕ => -(j : ℤ))) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hl, hr⟩, hodd⟩
      rcases lt_trichotomy z 0 with hz | rfl | hz
      · right
        refine ⟨z.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rcases hodd with ⟨r, hr'⟩
        exact ⟨(-r - 1).toNat, by omega⟩
      · exact absurd hodd (by decide)
      · left
        refine ⟨z.natAbs, ⟨⟨by omega, by omega⟩, ?_⟩, by omega⟩
        rcases hodd with ⟨r, hr'⟩
        exact ⟨r.toNat, by omega⟩
    · rintro (⟨j, ⟨⟨h1j, h2j⟩, ⟨r, rfl⟩⟩, rfl⟩ | ⟨j, ⟨⟨h1j, h2j⟩, ⟨r, rfl⟩⟩, rfl⟩)
      · exact ⟨⟨by omega, by omega⟩, ⟨(r : ℤ), by push_cast; ring⟩⟩
      · exact ⟨⟨by omega, by omega⟩, ⟨-(r : ℤ) - 1, by push_cast; ring⟩⟩
  rw [hsplit]
  have hdisj : Disjoint (((Finset.Icc 1 81).filter Odd).image (fun j : ℕ => (j : ℤ)))
      (((Finset.Icc 1 81).filter Odd).image (fun j : ℕ => -(j : ℤ))) := by
    rw [Finset.disjoint_left]
    intro z h1z h2z
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc] at h1z h2z
    obtain ⟨j1, ⟨⟨h1j, _⟩, _⟩, rfl⟩ := h1z
    obtain ⟨j2, ⟨⟨h2j, _⟩, _⟩, hneg⟩ := h2z
    omega
  rw [Finset.sum_union hdisj,
      Finset.sum_image (fun a _ b _ h => by omega),
      Finset.sum_image (fun a _ b _ h => by omega),
      ← Finset.sum_add_distrib, ← Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pentagonal_nat, pentagonal_neg_nat]

/-! ### Part 7: Final assembly — `limb P n = OMA.S_oeis_a000041.a n` and `H1` -/

private lemma limb_eq_a (P : ℕ) (hchk : checkAllAux P = true) :
    ∀ n ≤ N, limb P n = OMA.S_oeis_a000041.a n := by
  unfold checkAllAux at hchk
  simp only [Bool.and_eq_true, Nat.beq_eq] at hchk
  have hkron : (P * phiPos) % base ^ (N + 1) = (P * phiNeg + 1) % base ^ (N + 1) := by
    have h1 : (P * phiPos) % 2 ^ (B * (N + 1)) = (P * phiNeg + 1) % 2 ^ (B * (N + 1)) := hchk.1
    rw [base_pow_eq]
    exact h1
  have htree := checkTreeF_sound 15 P 0 (N + 1) hchk.2
  have hlt_limb : ∀ i < N + 1, limb P i < bound354 := fun i hi => (htree i hi).1
  have hbound_mul : (N + 1) * bound354 + 1 < base := by
    rw [bound354_eq, base]
    have h1 : N + 1 < 2 ^ 14 := by decide
    have h2 : 2 ^ 14 * 2 ^ 354 + 1 < 2 ^ 740 := by
      have hmul : 2 ^ 14 * 2 ^ 354 = 2 ^ 368 := by rw [← pow_add]
      rw [hmul]
      have hlt1 : 2 ^ 368 < 2 ^ 739 := Nat.pow_lt_pow_right (by omega) (by omega)
      have hlt2 : 1 < 2 ^ 739 := Nat.one_lt_pow (by omega) (by omega)
      have hsum : 2 ^ 739 + 2 ^ 739 = 2 ^ 740 := by
        rw [show (2 ^ 740 : ℕ) = 2 ^ 739 * 2 from pow_succ 2 739, mul_two]
      omega
    calc (N + 1) * 2 ^ 354 + 1
        ≤ 2 ^ 14 * 2 ^ 354 + 1 := Nat.add_le_add_right (Nat.mul_le_mul_right _ (le_of_lt h1)) 1
      _ < 2 ^ 740 := h2
  have hdPos_le : ∀ m, dPos m ≤ 1 := fun m => by unfold dPos; split_ifs <;> omega
  have hdNeg_le : ∀ m, dNeg m ≤ 1 := fun m => by unfold dNeg; split_ifs <;> omega
  have hconvPos_lt : ∀ n < N + 1,
      (∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i)) < base := by
    intro n hn
    have hle : ∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i) ≤ (n + 1) * bound354 := by
      calc ∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i)
          ≤ ∑ _i ∈ Finset.range (n + 1), bound354 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < N + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
            calc limb P i * dPos (n - i)
                ≤ bound354 * 1 := Nat.mul_le_mul (le_of_lt (hlt_limb i hi')) (hdPos_le (n - i))
              _ = bound354 := mul_one _
      _ = (n + 1) * bound354 := by simp
    have : (n + 1) * bound354 ≤ (N + 1) * bound354 := Nat.mul_le_mul_right _ hn
    omega
  have hconvNeg_lt : ∀ n < N + 1,
      (∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) + (if n = 0 then 1 else 0) < base := by
    intro n hn
    have hle : ∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i) ≤ (n + 1) * bound354 := by
      calc ∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)
          ≤ ∑ _i ∈ Finset.range (n + 1), bound354 := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i < N + 1 := lt_of_lt_of_le (Finset.mem_range.mp hi) hn
            calc limb P i * dNeg (n - i)
                ≤ bound354 * 1 := Nat.mul_le_mul (le_of_lt (hlt_limb i hi')) (hdNeg_le (n - i))
              _ = bound354 := mul_one _
      _ = (n + 1) * bound354 := by simp
    have : (n + 1) * bound354 ≤ (N + 1) * bound354 := Nat.mul_le_mul_right _ hn
    split_ifs <;> omega
  have hlhs : (P * phiPos) % base ^ (N + 1) =
      ∑ n ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i)) * base ^ n := by
    have h1 : (P * phiPos) % base ^ (N + 1) =
        ((P % base ^ (N + 1)) * phiPos) % base ^ (N + 1) := by
      conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    rw [h1, mod_base_pow_eq_sum_limb P (N + 1), phiPos_eq_sum, sum_mul_mod_pow,
        Nat.mod_eq_of_lt (sum_digits_lt base_pos (N + 1) _ hconvPos_lt)]
  have hrhs : (P * phiNeg + 1) % base ^ (N + 1) =
      ∑ n ∈ Finset.range (N + 1),
        ((∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) + (if n = 0 then 1 else 0)) *
          base ^ n := by
    have hneg_mul : (P * phiNeg) % base ^ (N + 1) =
        ∑ n ∈ Finset.range (N + 1),
          (∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) * base ^ n := by
      have h1 : (P * phiNeg) % base ^ (N + 1) =
          ((P % base ^ (N + 1)) * phiNeg) % base ^ (N + 1) := by
        conv_rhs => rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [h1, mod_base_pow_eq_sum_limb P (N + 1), phiNeg_eq_sum, sum_mul_mod_pow,
          Nat.mod_eq_of_lt (sum_digits_lt base_pos (N + 1) _
            (fun n hn => by have := hconvNeg_lt n hn; split_ifs at this <;> omega))]
    have hadd1 : (∑ n ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) * base ^ n) + 1 =
      ∑ n ∈ Finset.range (N + 1),
        ((∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) + (if n = 0 then 1 else 0)) *
          base ^ n := by
      have h1sum : (1 : ℕ) = ∑ n ∈ Finset.range (N + 1), (if n = 0 then 1 else 0) * base ^ n := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · intro h0; simp at h0
      conv_lhs => arg 2; rw [h1sum]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun n _ => by ring
    have h1lt : 1 < base ^ (N + 1) := by
      have hb1 : 1 < base := by unfold base B; exact Nat.one_lt_pow (by omega) (by omega)
      exact one_lt_pow₀ hb1 (Nat.succ_ne_zero N)
    rw [Nat.add_mod, hneg_mul, Nat.mod_eq_of_lt h1lt, hadd1,
        Nat.mod_eq_of_lt (sum_digits_lt base_pos (N + 1) _ hconvNeg_lt)]
  have hsum_eq :
      ∑ n ∈ Finset.range (N + 1),
        (∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i)) * base ^ n =
      ∑ n ∈ Finset.range (N + 1),
        ((∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i)) + (if n = 0 then 1 else 0)) *
          base ^ n := by
    rw [← hlhs, ← hrhs, hkron]
  have hconv_eq : ∀ n ≤ N,
      ∑ i ∈ Finset.range (n + 1),
        (limb P i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i) =
      if n = 0 then 1 else 0 := by
    intro n hn
    have hdig := congrArg (fun x => x / base ^ n % base) hsum_eq
    rw [sum_digits_limb base_pos (N + 1) _ hconvPos_lt n (Nat.lt_succ_of_le hn),
        sum_digits_limb base_pos (N + 1) _ hconvNeg_lt n (Nat.lt_succ_of_le hn)] at hdig
    have hdigZ : ((∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i) : ℕ) : ℤ) =
        ((∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i) : ℕ) : ℤ) +
          (if n = 0 then (1 : ℤ) else 0) := by
      split_ifs with hn0
      · rw [if_pos hn0] at hdig
        exact_mod_cast hdig
      · rw [if_neg hn0, add_zero] at hdig
        rw [add_zero]
        exact_mod_cast hdig
    have hsub : ∑ i ∈ Finset.range (n + 1),
        (limb P i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i) =
        ((∑ i ∈ Finset.range (n + 1), limb P i * dPos (n - i) : ℕ) : ℤ) -
        ((∑ i ∈ Finset.range (n + 1), limb P i * dNeg (n - i) : ℕ) : ℤ) := by
      push_cast
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [coeff_pentagonal_eq_sub]; ring
    rw [hsub, hdigZ]; ring
  -- Strong induction on n ≤ N
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    have hc := hconv_eq n hn
    have ha := pent_conv_a n
    rw [Finset.sum_range_succ] at hc ha
    have hc0 : (PowerSeries.pentagonalSeries ℤ).coeff 0 = 1 := by
      have h0 : pentagonal (0 : ℤ) = 0 := rfl
      rw [← h0, PowerSeries.coeff_pentagonalSeries_pentagonal]; rfl
    rw [Nat.sub_self, hc0, mul_one] at hc ha
    have hprev : ∑ i ∈ Finset.range n, (limb P i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i) =
        ∑ i ∈ Finset.range n, (OMA.S_oeis_a000041.a i : ℤ) * (PowerSeries.pentagonalSeries ℤ).coeff (n - i) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      have hilt : i < n := Finset.mem_range.mp hi
      rw [ih i hilt (le_trans (le_of_lt hilt) hn)]
    rw [hprev] at hc
    exact_mod_cast (by linarith : (limb P n : ℤ) = (OMA.S_oeis_a000041.a n : ℤ))

private theorem main_from_check (P : ℕ) (hchk : checkAllAux P = true) :
    OMA.R_oeis_a000041_R1_H1_R1.H1 := by
  intro n y p hn150 hn10000 hp hy
  have hchk' := hchk
  unfold checkAllAux at hchk'
  simp only [Bool.and_eq_true] at hchk'
  have htree := checkTreeF_sound 15 P 0 (N + 1) hchk'.2 n (Nat.lt_succ_of_le hn10000)
  have hval := htree.2 (by simpa using hn150)
  rw [← limb_eq_a P hchk n hn10000]
  exact checkVal_sound hval hp hy

end OMA.P_oeis_a000041_R1_H1_R1_H1

theorem OMA.solution : OMA.R_oeis_a000041_R1_H1_R1.H1 :=
  OMA.P_oeis_a000041_R1_H1_R1_H1.main_from_check
    OMA.P_oeis_a000041_R1_H1_R1_H1.bigP
    OMA.P_oeis_a000041_R1_H1_R1_H1.checkAll_ok
