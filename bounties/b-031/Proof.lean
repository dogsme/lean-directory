import OrcaWhirlpoolMath

open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048


-- Nat core for b-031 (scratch, no Mathlib)
namespace B031

def posPairs : List (Nat × Nat) :=
  [(0, 79232123823359799118286999567),
   (1, 79236085330515764027303304731),
   (2, 79244008939048815603706035061),
   (3, 79259858533276714757314932305),
   (4, 79291567232598584799939703904),
   (5, 79355022692464371645785046466),
   (6, 79482085999252804386437311141),
   (7, 79736823300114093921829183326),
   (8, 80248749790819932309965073892),
   (9, 81282483887344747381513967011),
   (10, 83390072131320151908154831281),
   (11, 87770609709833776024991924138),
   (12, 97234110755111693312479820773),
   (13, 119332217159966728226237229890),
   (14, 179736315981702064433883588727),
   (15, 407748233172238350107850275304),
   (16, 2098478828474011932436660412517),
   (17, 55581415166113811149459800483533),
   (18, 38992368544603139932233054999993551)]

def negPairs : List (Nat × Nat) :=
  [(0, 18445821805675392311),
   (1, 18444899583751176498),
   (2, 18443055278223354162),
   (3, 18439367220385604838),
   (4, 18431993317065449817),
   (5, 18417254355718160513),
   (6, 18387811781193591352),
   (7, 18329067761203520168),
   (8, 18212142134806087854),
   (9, 17980523815641551639),
   (10, 17526086738831147013),
   (11, 16651378430235024244),
   (12, 15030750278693429944),
   (13, 12247334978882834399),
   (14, 8131365268884726200),
   (15, 3584323654723342297),
   (16, 696457651847595233),
   (17, 26294789957452057),
   (18, 37481735321082)]

/-- Run the bit steps: for each (bit, constant), if the bit is set in `t`,
replace `x` by `x * c / S`, else keep `x`. -/
def runStep (S t : Nat) : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (b, c) :: rest, x =>
      runStep S t rest (if t.testBit b then x * c / S else x)

/-- Run all steps unconditionally. -/
def runAll (S : Nat) : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (_, c) :: rest, x => runAll S rest (x * c / S)

theorem runStep_append (S t : Nat) (l₁ l₂ : List (Nat × Nat)) (x : Nat) :
    runStep S t (l₁ ++ l₂) x = runStep S t l₂ (runStep S t l₁ x) := by
  induction l₁ generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [List.cons_append, runStep]
    exact ih _

theorem runStep_eq_of_bits_eq {S t t' : Nat} {cs : List (Nat × Nat)}
    (h : ∀ p ∈ cs, t.testBit p.1 = t'.testBit p.1) (x : Nat) :
    runStep S t cs x = runStep S t' cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep]
    rw [h (b, c) (by simp)]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

theorem runStep_all_set {S t : Nat} {cs : List (Nat × Nat)}
    (h : ∀ p ∈ cs, t.testBit p.1 = true) (x : Nat) :
    runStep S t cs x = runAll S cs x := by
  induction cs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep, runAll, h (b, c) (by simp), ite_true]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

theorem runStep_none_set {S t : Nat} {cs : List (Nat × Nat)}
    (h : ∀ p ∈ cs, t.testBit p.1 = false) (x : Nat) :
    runStep S t cs x = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep, h (b, c) (by simp), ite_false]
    exact ih (fun q hq => h q (List.mem_cons_of_mem _ hq)) _

/-- One positive step preserves (at least) the difference. -/
theorem step_diff_pos {S c x y : Nat} (hS : 0 < S) (hc : S ≤ c) (hxy : x ≤ y) :
    x * c / S + (y - x) ≤ y * c / S := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
  simp only [Nat.add_sub_cancel_left]
  have h1 : x * c + S * d ≤ (x + d) * c := by
    rw [Nat.add_mul]
    have hd : S * d ≤ d * c := by
      rw [Nat.mul_comm d c]
      exact Nat.mul_le_mul_right d hc
    exact Nat.add_le_add_left hd _
  have h2 := Nat.div_le_div_right h1 (c := S)
  rwa [Nat.add_mul_div_left _ _ hS] at h2

/-- Positive steps (constants at least `S`) preserve the difference. -/
theorem runStep_diff_pos {S t : Nat} (hS : 0 < S) {cs : List (Nat × Nat)}
    (hc : ∀ p ∈ cs, S ≤ p.2) {x y : Nat} (hxy : x ≤ y) :
    runStep S t cs x + (y - x) ≤ runStep S t cs y := by
  induction cs generalizing x y with
  | nil => simp only [runStep]; omega
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep]
    by_cases hb : t.testBit b
    · rw [ite_eq_left hb, ite_eq_left hb]
      have hc' : S ≤ c := hc (b, c) (by simp)
      have hstep := step_diff_pos hS hc' hxy
      have hle : x * c / S ≤ y * c / S := Nat.div_le_div_right (Nat.mul_le_mul_right c hxy)
      have := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hle
      omega
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hxy

theorem prod_le_pow {S : Nat} {cs : List (Nat × Nat)}
    (hc : ∀ p ∈ cs, p.2 ≤ S) :
    (cs.map Prod.snd).prod ≤ S ^ cs.length := by
  induction cs with
  | nil => simp
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.pow_succ']
    have hc' : c ≤ S := hc (b, c) (by simp)
    exact Nat.mul_le_mul hc'
      (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)))

/-- One negative step: `d * c ≤ S * (d' + 1)` where `d'` is the new difference.
Also holds for the identity step when `c ≤ S`. -/
theorem step_diff_neg {S c x y : Nat} (hS : 0 < S) (hc : c ≤ S) (hxy : x ≤ y)
    (hb : Bool) :
    (y - x) * c ≤ S * (((if hb then y * c / S else y) - (if hb then x * c / S else x)) + 1) := by
  cases hb with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    calc (y - x) * c ≤ (y - x) * S := Nat.mul_le_mul_left _ hc
      _ = S * (y - x) := Nat.mul_comm _ _
      _ ≤ S * (y - x + 1) := Nat.mul_le_mul_left S (by omega)
  | true =>
    simp only [↓reduceIte]
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hxy
    simp only [Nat.add_sub_cancel_left]
    have hle : x * c / S ≤ (x + d) * c / S :=
      Nat.div_le_div_right (Nat.mul_le_mul_right c (Nat.le_add_right x d))
    have hA : S * (x * c / S) ≤ x * c := by
      rw [Nat.mul_comm]; exact Nat.div_mul_le_self _ _
    have hB : (x + d) * c < S * ((x + d) * c / S + 1) := by
      have h := Nat.div_add_mod ((x + d) * c) S
      have hm := Nat.mod_lt ((x + d) * c) hS
      have : S * ((x + d) * c / S + 1) = S * ((x + d) * c / S) + S := by
        rw [Nat.mul_add, Nat.mul_one]
      omega
    have hC : S * ((x + d) * c / S - x * c / S + 1) + S * (x * c / S)
        = S * ((x + d) * c / S + 1) := by
      rw [← Nat.mul_add]
      congr 1
      omega
    have hD : (x + d) * c = x * c + d * c := Nat.add_mul x d c
    omega

/-- Negative steps shrink the difference by at most the product of the
constants (over `S ^ length`), up to one unit of rounding per step. -/
theorem runStep_diff_neg {S t : Nat} (hS : 0 < S) {cs : List (Nat × Nat)}
    (hc : ∀ p ∈ cs, p.2 ≤ S) {x y : Nat} (hxy : x ≤ y) :
    (y - x) * (cs.map Prod.snd).prod
      ≤ S ^ cs.length * ((runStep S t cs y - runStep S t cs x) + cs.length) := by
  induction cs generalizing x y with
  | nil => simp [runStep]
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep, List.map_cons, List.prod_cons, List.length_cons]
    generalize hx₁ : (if t.testBit b = true then x * c / S else x) = x₁
    generalize hy₁ : (if t.testBit b = true then y * c / S else y) = y₁
    have hle : x₁ ≤ y₁ := by
      rw [← hx₁, ← hy₁]
      by_cases hb : t.testBit b <;> simp only [hb, ↓reduceIte]
      · exact Nat.div_le_div_right (Nat.mul_le_mul_right c hxy)
      · exact hxy
    have hstep : (y - x) * c ≤ S * ((y₁ - x₁) + 1) := by
      rw [← hx₁, ← hy₁]
      exact step_diff_neg hS (show c ≤ S from hc (b, c) (by simp)) hxy _
    have hih := ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) hle
    have hprod : (rest.map Prod.snd).prod ≤ S ^ rest.length :=
      prod_le_pow (fun q hq => hc q (List.mem_cons_of_mem _ hq))
    -- combine: (y-x) * (c * P) ≤ S * ((y₁-x₁)+1) * P
    --   = S * ((y₁-x₁) * P + P) ≤ S * (S^n * (diff + n) + S^n)
    --   = S^(n+1) * (diff + (n+1))
    have h1 : (y - x) * (c * (rest.map Prod.snd).prod)
        ≤ S * ((y₁ - x₁) + 1) * (rest.map Prod.snd).prod := by
      rw [← Nat.mul_assoc]
      exact Nat.mul_le_mul_right _ hstep
    have h2 : S * ((y₁ - x₁) + 1) * (rest.map Prod.snd).prod
        = S * ((y₁ - x₁) * (rest.map Prod.snd).prod + (rest.map Prod.snd).prod) := by
      rw [Nat.mul_assoc, Nat.add_mul, Nat.one_mul]
    have h3 : S * ((y₁ - x₁) * (rest.map Prod.snd).prod + (rest.map Prod.snd).prod)
        ≤ S * (S ^ rest.length * ((runStep S t rest y₁ - runStep S t rest x₁) + rest.length)
            + S ^ rest.length) :=
      Nat.mul_le_mul_left S (Nat.add_le_add hih hprod)
    have h4 : S * (S ^ rest.length * ((runStep S t rest y₁ - runStep S t rest x₁) + rest.length)
            + S ^ rest.length)
        = S ^ (rest.length + 1)
            * ((runStep S t rest y₁ - runStep S t rest x₁) + (rest.length + 1)) := by
      rw [Nat.pow_succ', Nat.mul_assoc]
      congr 1
    calc (y - x) * (c * (rest.map Prod.snd).prod)
        ≤ S * ((y₁ - x₁) + 1) * (rest.map Prod.snd).prod := h1
      _ = S * ((y₁ - x₁) * (rest.map Prod.snd).prod + (rest.map Prod.snd).prod) := h2
      _ ≤ S * (S ^ rest.length * ((runStep S t rest y₁ - runStep S t rest x₁) + rest.length)
            + S ^ rest.length) := h3
      _ = S ^ (rest.length + 1)
            * ((runStep S t rest y₁ - runStep S t rest x₁) + (rest.length + 1)) := h4

theorem carry_bits {t k : Nat}
    (hlow : ∀ j < k, t.testBit j = true) (hk : t.testBit k = false) :
    (∀ j < k, (t + 1).testBit j = false) ∧ (t + 1).testBit k = true
      ∧ ∀ j > k, (t + 1).testBit j = t.testBit j := by
  have hmod : t % 2 ^ (k + 1) = 2 ^ k - 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hjk : j < k
    · simp [hjk, hlow j hjk, show j < k + 1 by omega]
    · by_cases hje : j = k
      · subst hje; simp [hk]
      · have h1 : ¬ j < k + 1 := by omega
        simp [hjk, h1]
  have hpow : 0 < 2 ^ k := Nat.two_pow_pos k
  have hpow1 : 2 ^ (k + 1) = 2 * 2 ^ k := Nat.pow_succ'
  obtain ⟨q, ht⟩ : ∃ q, t = 2 ^ (k + 1) * q + (2 ^ k - 1) := by
    refine ⟨t / 2 ^ (k + 1), ?_⟩
    have h := Nat.div_add_mod t (2 ^ (k + 1))
    rw [hmod] at h
    omega
  have ht1 : t + 1 = 2 ^ (k + 1) * q + 2 ^ k := by omega
  have hb1 : 2 ^ k - 1 < 2 ^ (k + 1) := by omega
  have hb2 : 2 ^ k < 2 ^ (k + 1) := by omega
  refine ⟨?_, ?_, ?_⟩
  · intro j hj
    rw [ht1, Nat.testBit_two_pow_mul_add q hb2 j, ite_eq_left (by omega : j < k + 1),
      Nat.testBit_two_pow]
    simp [show k ≠ j by omega]
  · rw [ht1, Nat.testBit_two_pow_mul_add q hb2 k, ite_eq_left (by omega : k < k + 1),
      Nat.testBit_two_pow]
    simp
  · intro j hj
    rw [ht1, ht, Nat.testBit_two_pow_mul_add q hb2 j,
      Nat.testBit_two_pow_mul_add q hb1 j, ite_eq_right (by omega : ¬ j < k + 1),
      ite_eq_right (by omega : ¬ j < k + 1)]

theorem pos_successor_of_carry {t k c : Nat} {lower higher : List (Nat × Nat)}
    (hsplit : posPairs = lower ++ (k, c) :: higher)
    (hlow_lt : ∀ p ∈ lower, p.1 < k)
    (hhigh_gt : ∀ p ∈ higher, k < p.1)
    (hhigh_const : ∀ p ∈ higher, 2 ^ 96 ≤ p.2)
    (hcarry : ∀ j < k, t.testBit j = true)
    (hkbit : t.testBit k = false)
    (hdiff : runAll (2 ^ 96) lower (2 ^ 96) + 2 ^ 32 < c) :
    runStep (2 ^ 96) t posPairs (2 ^ 96) + 2 ^ 32
      ≤ runStep (2 ^ 96) (t + 1) posPairs (2 ^ 96) := by
  obtain ⟨h1low, h1k, h1high⟩ := carry_bits hcarry hkbit
  have hA : runStep (2 ^ 96) t lower (2 ^ 96) = runAll (2 ^ 96) lower (2 ^ 96) :=
    runStep_all_set (fun p hp => hcarry p.1 (hlow_lt p hp)) _
  have hB : runStep (2 ^ 96) (t + 1) lower (2 ^ 96) = 2 ^ 96 :=
    runStep_none_set (fun p hp => h1low p.1 (hlow_lt p hp)) _
  have hC : runStep (2 ^ 96) t ((k, c) :: higher) (runAll (2 ^ 96) lower (2 ^ 96))
      = runStep (2 ^ 96) t higher (runAll (2 ^ 96) lower (2 ^ 96)) := by
    simp only [runStep, hkbit, Bool.false_eq_true, ↓reduceIte]
  have hD : runStep (2 ^ 96) (t + 1) ((k, c) :: higher) (2 ^ 96)
      = runStep (2 ^ 96) (t + 1) higher c := by
    simp only [runStep, h1k, ↓reduceIte]
    congr 1
    exact Nat.mul_div_cancel_left c (Nat.two_pow_pos 96)
  have hE : runStep (2 ^ 96) (t + 1) higher c = runStep (2 ^ 96) t higher c :=
    runStep_eq_of_bits_eq (fun p hp => h1high p.1 (hhigh_gt p hp)) _
  have hdiff' := runStep_diff_pos (S := 2 ^ 96) (t := t) (Nat.two_pow_pos 96) hhigh_const
    (show runAll (2 ^ 96) lower (2 ^ 96) ≤ c by omega)
  rw [hsplit, runStep_append, runStep_append, hA, hB, hC, hD, hE]
  omega

theorem neg_successor_of_carry {t k c : Nat} {lower higher : List (Nat × Nat)}
    (hsplit : negPairs = lower ++ (k, c) :: higher)
    (hlow_lt : ∀ p ∈ lower, p.1 < k)
    (hhigh_gt : ∀ p ∈ higher, k < p.1)
    (hhigh_const : ∀ p ∈ higher, p.2 ≤ 2 ^ 64)
    (hcarry : ∀ j < k, t.testBit j = true)
    (hkbit : t.testBit k = false)
    (hlt : c < runAll (2 ^ 64) lower (2 ^ 64))
    (hdiff : (2 ^ 64) ^ higher.length * higher.length
      < (runAll (2 ^ 64) lower (2 ^ 64) - c) * (higher.map Prod.snd).prod) :
    runStep (2 ^ 64) (t + 1) negPairs (2 ^ 64)
      < runStep (2 ^ 64) t negPairs (2 ^ 64) := by
  obtain ⟨h1low, h1k, h1high⟩ := carry_bits hcarry hkbit
  have hA : runStep (2 ^ 64) t lower (2 ^ 64) = runAll (2 ^ 64) lower (2 ^ 64) :=
    runStep_all_set (fun p hp => hcarry p.1 (hlow_lt p hp)) _
  have hB : runStep (2 ^ 64) (t + 1) lower (2 ^ 64) = 2 ^ 64 :=
    runStep_none_set (fun p hp => h1low p.1 (hlow_lt p hp)) _
  have hC : runStep (2 ^ 64) t ((k, c) :: higher) (runAll (2 ^ 64) lower (2 ^ 64))
      = runStep (2 ^ 64) t higher (runAll (2 ^ 64) lower (2 ^ 64)) := by
    simp only [runStep, hkbit, Bool.false_eq_true, ↓reduceIte]
  have hD : runStep (2 ^ 64) (t + 1) ((k, c) :: higher) (2 ^ 64)
      = runStep (2 ^ 64) (t + 1) higher c := by
    simp only [runStep, h1k, ↓reduceIte]
    congr 1
    exact Nat.mul_div_cancel_left c (Nat.two_pow_pos 64)
  have hE : runStep (2 ^ 64) (t + 1) higher c = runStep (2 ^ 64) t higher c :=
    runStep_eq_of_bits_eq (fun p hp => h1high p.1 (hhigh_gt p hp)) _
  have hbound := runStep_diff_neg (S := 2 ^ 64) (t := t) (Nat.two_pow_pos 64)
    hhigh_const (show c ≤ runAll (2 ^ 64) lower (2 ^ 64) by omega)
  rw [hsplit, runStep_append, runStep_append, hA, hB, hC, hD, hE]
  by_cases hlt' : runStep (2 ^ 64) t higher c
      < runStep (2 ^ 64) t higher (runAll (2 ^ 64) lower (2 ^ 64))
  · exact hlt'
  · exfalso
    have hz : runStep (2 ^ 64) t higher (runAll (2 ^ 64) lower (2 ^ 64))
        - runStep (2 ^ 64) t higher c = 0 := by omega
    rw [hz, Nat.zero_add] at hbound
    omega


theorem le_of_all_testBits {t n : Nat} (h : ∀ j < n, t.testBit j = true) :
    2 ^ n - 1 ≤ t := by
  have hmod : t % 2 ^ n = 2 ^ n - 1 := by
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one]
    by_cases hj : j < n
    · simp [hj, h j hj]
    · simp [hj]
  have hdiv := Nat.div_add_mod t (2 ^ n)
  rw [hmod] at hdiv
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  omega

theorem pos_successor {t : Nat} (ht : t < 443636) :
    runStep (2 ^ 96) t posPairs (2 ^ 96) + 2 ^ 32
      ≤ runStep (2 ^ 96) (t + 1) posPairs (2 ^ 96) := by
  cases h0 : t.testBit 0 with
  | false =>
    exact pos_successor_of_carry (lower := []) (higher := [(1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 0) (c := 79232123823359799118286999567) rfl (by decide) (by decide) (by decide) (by intro j hj; omega) h0 (by decide)
  | true =>
    cases h1 : t.testBit 1 with
    | false =>
      exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567)]) (higher := [(2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 1) (c := 79236085330515764027303304731) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 := (by omega); rcases hdisj with rfl <;> assumption) h1 (by decide)
    | true =>
      cases h2 : t.testBit 2 with
      | false =>
        exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)]) (higher := [(3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 2) (c := 79244008939048815603706035061) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 := (by omega); rcases hdisj with rfl | rfl <;> assumption) h2 (by decide)
      | true =>
        cases h3 : t.testBit 3 with
        | false =>
          exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)]) (higher := [(4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 3) (c := 79259858533276714757314932305) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases hdisj with rfl | rfl|rfl <;> assumption) h3 (by decide)
        | true =>
          cases h4 : t.testBit 4 with
          | false =>
            exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)]) (higher := [(5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 4) (c := 79291567232598584799939703904) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl <;> assumption) h4 (by decide)
          | true =>
            cases h5 : t.testBit 5 with
            | false =>
              exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)]) (higher := [(6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 5) (c := 79355022692464371645785046466) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl <;> assumption) h5 (by decide)
            | true =>
              cases h6 : t.testBit 6 with
              | false =>
                exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)]) (higher := [(7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 6) (c := 79482085999252804386437311141) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h6 (by decide)
              | true =>
                cases h7 : t.testBit 7 with
                | false =>
                  exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)]) (higher := [(8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 7) (c := 79736823300114093921829183326) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h7 (by decide)
                | true =>
                  cases h8 : t.testBit 8 with
                  | false =>
                    exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)]) (higher := [(9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 8) (c := 80248749790819932309965073892) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h8 (by decide)
                  | true =>
                    cases h9 : t.testBit 9 with
                    | false =>
                      exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)]) (higher := [(10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 9) (c := 81282483887344747381513967011) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h9 (by decide)
                    | true =>
                      cases h10 : t.testBit 10 with
                      | false =>
                        exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)]) (higher := [(11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 10) (c := 83390072131320151908154831281) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h10 (by decide)
                      | true =>
                        cases h11 : t.testBit 11 with
                        | false =>
                          exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)]) (higher := [(12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 11) (c := 87770609709833776024991924138) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h11 (by decide)
                        | true =>
                          cases h12 : t.testBit 12 with
                          | false =>
                            exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)]) (higher := [(13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 12) (c := 97234110755111693312479820773) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h12 (by decide)
                          | true =>
                            cases h13 : t.testBit 13 with
                            | false =>
                              exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)]) (higher := [(14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 13) (c := 119332217159966728226237229890) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h13 (by decide)
                            | true =>
                              cases h14 : t.testBit 14 with
                              | false =>
                                exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)]) (higher := [(15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 14) (c := 179736315981702064433883588727) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h14 (by decide)
                              | true =>
                                cases h15 : t.testBit 15 with
                                | false =>
                                  exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)]) (higher := [(16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 15) (c := 407748233172238350107850275304) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h15 (by decide)
                                | true =>
                                  cases h16 : t.testBit 16 with
                                  | false =>
                                    exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)]) (higher := [(17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]) (k := 16) (c := 2098478828474011932436660412517) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h16 (by decide)
                                  | true =>
                                    cases h17 : t.testBit 17 with
                                    | false =>
                                      exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)]) (higher := [(18, 38992368544603139932233054999993551)]) (k := 17) (c := 55581415166113811149459800483533) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h17 (by decide)
                                    | true =>
                                      cases h18 : t.testBit 18 with
                                      | false =>
                                        exact pos_successor_of_carry (lower := [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)]) (higher := []) (k := 18) (c := 38992368544603139932233054999993551) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h18 (by decide)
                                      | true =>
                                        exfalso
                                        have hge := le_of_all_testBits (t := t) (n := 19) (by
                                          intro j hj
                                          have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
                                          rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption)
                                        omega

theorem neg_successor {t : Nat} (ht : t < 443636) :
    runStep (2 ^ 64) (t + 1) negPairs (2 ^ 64)
      < runStep (2 ^ 64) t negPairs (2 ^ 64) := by
  cases h0 : t.testBit 0 with
  | false =>
    exact neg_successor_of_carry (lower := []) (higher := [(1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 0) (c := 18445821805675392311) rfl (by decide) (by decide) (by decide) (by intro j hj; omega) h0 (by decide) (by decide)
  | true =>
    cases h1 : t.testBit 1 with
    | false =>
      exact neg_successor_of_carry (lower := [(0, 18445821805675392311)]) (higher := [(2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 1) (c := 18444899583751176498) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 := (by omega); rcases hdisj with rfl <;> assumption) h1 (by decide) (by decide)
    | true =>
      cases h2 : t.testBit 2 with
      | false =>
        exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498)]) (higher := [(3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 2) (c := 18443055278223354162) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 := (by omega); rcases hdisj with rfl | rfl <;> assumption) h2 (by decide) (by decide)
      | true =>
        cases h3 : t.testBit 3 with
        | false =>
          exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162)]) (higher := [(4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 3) (c := 18439367220385604838) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases hdisj with rfl | rfl|rfl <;> assumption) h3 (by decide) (by decide)
        | true =>
          cases h4 : t.testBit 4 with
          | false =>
            exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838)]) (higher := [(5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 4) (c := 18431993317065449817) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl <;> assumption) h4 (by decide) (by decide)
          | true =>
            cases h5 : t.testBit 5 with
            | false =>
              exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817)]) (higher := [(6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 5) (c := 18417254355718160513) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl <;> assumption) h5 (by decide) (by decide)
            | true =>
              cases h6 : t.testBit 6 with
              | false =>
                exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513)]) (higher := [(7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 6) (c := 18387811781193591352) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h6 (by decide) (by decide)
              | true =>
                cases h7 : t.testBit 7 with
                | false =>
                  exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352)]) (higher := [(8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 7) (c := 18329067761203520168) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h7 (by decide) (by decide)
                | true =>
                  cases h8 : t.testBit 8 with
                  | false =>
                    exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168)]) (higher := [(9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 8) (c := 18212142134806087854) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h8 (by decide) (by decide)
                  | true =>
                    cases h9 : t.testBit 9 with
                    | false =>
                      exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854)]) (higher := [(10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 9) (c := 17980523815641551639) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h9 (by decide) (by decide)
                    | true =>
                      cases h10 : t.testBit 10 with
                      | false =>
                        exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639)]) (higher := [(11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 10) (c := 17526086738831147013) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h10 (by decide) (by decide)
                      | true =>
                        cases h11 : t.testBit 11 with
                        | false =>
                          exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013)]) (higher := [(12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 11) (c := 16651378430235024244) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h11 (by decide) (by decide)
                        | true =>
                          cases h12 : t.testBit 12 with
                          | false =>
                            exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244)]) (higher := [(13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 12) (c := 15030750278693429944) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h12 (by decide) (by decide)
                          | true =>
                            cases h13 : t.testBit 13 with
                            | false =>
                              exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944)]) (higher := [(14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 13) (c := 12247334978882834399) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h13 (by decide) (by decide)
                            | true =>
                              cases h14 : t.testBit 14 with
                              | false =>
                                exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399)]) (higher := [(15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 14) (c := 8131365268884726200) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h14 (by decide) (by decide)
                              | true =>
                                cases h15 : t.testBit 15 with
                                | false =>
                                  exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200)]) (higher := [(16, 696457651847595233), (17, 26294789957452057), (18, 37481735321082)]) (k := 15) (c := 3584323654723342297) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h15 (by decide) (by decide)
                                | true =>
                                  cases h16 : t.testBit 16 with
                                  | false =>
                                    exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297)]) (higher := [(17, 26294789957452057), (18, 37481735321082)]) (k := 16) (c := 696457651847595233) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h16 (by decide) (by decide)
                                  | true =>
                                    cases h17 : t.testBit 17 with
                                    | false =>
                                      exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233)]) (higher := [(18, 37481735321082)]) (k := 17) (c := 26294789957452057) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h17 (by decide) (by decide)
                                    | true =>
                                      cases h18 : t.testBit 18 with
                                      | false =>
                                        exact neg_successor_of_carry (lower := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)]) (higher := []) (k := 18) (c := 37481735321082) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h18 (by decide) (by decide)
                                      | true =>
                                        exfalso
                                        have hge := le_of_all_testBits (t := t) (n := 19) (by
                                          intro j hj
                                          have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := by omega
                                          rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption)
                                        omega


theorem le_of_successor {F : Nat → Nat} {bound : Nat}
    (h : ∀ t < bound, F t ≤ F (t + 1)) {s t : Nat} (hs : s ≤ t) (ht : t ≤ bound) :
    F s ≤ F t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  revert ht
  induction d with
  | zero => intro _; exact Nat.le_refl _
  | succ d ih =>
    intro ht
    have h1 : F s ≤ F (s + d) := ih (by omega) (show s + d ≤ bound by omega)
    have h2 : F (s + d) ≤ F (s + d + 1) := h (s + d) (by omega)
    have heq : s + (d + 1) = s + d + 1 := by omega
    rw [heq]
    exact Nat.le_trans h1 h2

theorem ge_of_successor {F : Nat → Nat} {bound : Nat}
    (h : ∀ t < bound, F (t + 1) ≤ F t) {s t : Nat} (hs : s ≤ t) (ht : t ≤ bound) :
    F t ≤ F s := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hs
  revert ht
  induction d with
  | zero => intro _; exact Nat.le_refl _
  | succ d ih =>
    intro ht
    have h1 : F (s + d) ≤ F s := ih (by omega) (show s + d ≤ bound by omega)
    have h2 : F (s + d + 1) ≤ F (s + d) := h (s + d) (by omega)
    have heq : s + (d + 1) = s + d + 1 := by omega
    rw [heq]
    exact Nat.le_trans h2 h1

/-- Positive ratio (before the final shift) is monotone up to the tick bound. -/
theorem posRatio_mono {s t : Nat} (hs : s ≤ t) (ht : t ≤ 443636) :
    runStep (2 ^ 96) s posPairs (2 ^ 96) ≤ runStep (2 ^ 96) t posPairs (2 ^ 96) :=
  le_of_successor (F := fun u => runStep (2 ^ 96) u posPairs (2 ^ 96)) (fun u hu => by have := pos_successor (t := u) hu; omega) hs ht

theorem posRatio_lt {t : Nat} (ht : t ≤ 443636) :
    runStep (2 ^ 96) t posPairs (2 ^ 96) < 2 ^ 128 := by
  have hmono := posRatio_mono ht (Nat.le_refl 443636)
  have hmax : runStep (2 ^ 96) 443636 posPairs (2 ^ 96) < 2 ^ 128 := by decide
  omega

theorem pos_final_strict {s t : Nat} (hst : s < t) (ht : t ≤ 443636) :
    runStep (2 ^ 96) s posPairs (2 ^ 96) / 2 ^ 32
      < runStep (2 ^ 96) t posPairs (2 ^ 96) / 2 ^ 32 := by
  have hsucc := pos_successor (show s < 443636 by omega)
  have hmono := posRatio_mono (show s + 1 ≤ t by omega) ht
  have hdiv : (runStep (2 ^ 96) s posPairs (2 ^ 96) + 2 ^ 32) / 2 ^ 32
      = runStep (2 ^ 96) s posPairs (2 ^ 96) / 2 ^ 32 + 1 := by
    rw [show runStep (2 ^ 96) s posPairs (2 ^ 96) + 2 ^ 32
          = runStep (2 ^ 96) s posPairs (2 ^ 96) + 2 ^ 32 * 1 by rw [Nat.mul_one],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos 32)]
  have hle : (runStep (2 ^ 96) s posPairs (2 ^ 96) + 2 ^ 32) / 2 ^ 32
      ≤ runStep (2 ^ 96) t posPairs (2 ^ 96) / 2 ^ 32 :=
    Nat.div_le_div_right (by omega)
  omega

theorem negRatio_antimono {s t : Nat} (hs : s ≤ t) (ht : t ≤ 443636) :
    runStep (2 ^ 64) t negPairs (2 ^ 64) ≤ runStep (2 ^ 64) s negPairs (2 ^ 64) :=
  ge_of_successor (F := fun u => runStep (2 ^ 64) u negPairs (2 ^ 64)) (fun u hu => by have := neg_successor (t := u) hu; omega) hs ht

theorem negRatio_strict {s t : Nat} (hst : s < t) (ht : t ≤ 443636) :
    runStep (2 ^ 64) t negPairs (2 ^ 64) < runStep (2 ^ 64) s negPairs (2 ^ 64) := by
  have hsucc := neg_successor (show s < 443636 by omega)
  have hanti := negRatio_antimono (show s + 1 ≤ t by omega) ht
  omega

theorem negRatio_le {a : Nat} (ha : a ≤ 443636) :
    runStep (2 ^ 64) a negPairs (2 ^ 64) ≤ 2 ^ 64 := by
  have hanti := negRatio_antimono (Nat.zero_le a) ha
  have h0 : runStep (2 ^ 64) 0 negPairs (2 ^ 64) = 2 ^ 64 := by decide
  omega

theorem negRatio_lt_of_pos {a : Nat} (ha1 : 1 ≤ a) (ha : a ≤ 443636) :
    runStep (2 ^ 64) a negPairs (2 ^ 64) < 2 ^ 64 := by
  have hanti := negRatio_antimono ha1 ha
  have h1 : runStep (2 ^ 64) 1 negPairs (2 ^ 64) < 2 ^ 64 := by decide
  omega

theorem posRatio_ge {t : Nat} (ht : t ≤ 443636) :
    2 ^ 96 ≤ runStep (2 ^ 96) t posPairs (2 ^ 96) := by
  have hmono := posRatio_mono (Nat.zero_le t) ht
  have h0 : runStep (2 ^ 96) 0 posPairs (2 ^ 96) = 2 ^ 96 := by decide
  omega



theorem runStep_mono_x {S t : Nat} {cs : List (Nat × Nat)} {x y : Nat} (hxy : x ≤ y) :
    runStep S t cs x ≤ runStep S t cs y := by
  induction cs generalizing x y with
  | nil => exact hxy
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep]
    by_cases hb : t.testBit b
    · rw [ite_eq_left hb, ite_eq_left hb]
      exact ih (Nat.div_le_div_right (Nat.mul_le_mul_right c hxy))
    · rw [ite_eq_right hb, ite_eq_right hb]
      exact ih hxy

theorem runStep_ge_self_pos {S t : Nat} (hS : 0 < S) {cs : List (Nat × Nat)}
    (hc : ∀ p ∈ cs, S ≤ p.2) (x : Nat) :
    x ≤ runStep S t cs x := by
  induction cs generalizing x with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep]
    by_cases hb : t.testBit b
    · rw [ite_eq_left hb]
      have hc' : S ≤ c := hc (b, c) (by simp)
      have hstep : x ≤ x * c / S := by
        rw [Nat.le_div_iff_mul_le hS]
        exact Nat.mul_le_mul_left x hc'
      exact Nat.le_trans hstep (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) _)
    · rw [ite_eq_right hb]
      exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) _

theorem runStep_le_self_neg {S t : Nat} (hS : 0 < S) {cs : List (Nat × Nat)}
    (hc : ∀ p ∈ cs, p.2 ≤ S) (x : Nat) :
    runStep S t cs x ≤ x := by
  induction cs generalizing x with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨b, c⟩ := p
    simp only [runStep]
    by_cases hb : t.testBit b
    · rw [ite_eq_left hb]
      have hc' : c ≤ S := hc (b, c) (by simp)
      have hstep : x * c / S ≤ x := by
        calc x * c / S ≤ x * S / S :=
              Nat.div_le_div_right (Nat.mul_le_mul_left x hc')
          _ = x := Nat.mul_div_cancel x hS
      exact Nat.le_trans (ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) _) hstep
    · rw [ite_eq_right hb]
      exact ih (fun q hq => hc q (List.mem_cons_of_mem _ hq)) _



-- U256 specs for b-031 (inside namespace B031, after Core)
abbrev U256 := math.u256_math.U256Muldiv
def B : Nat := 2 ^ 64
def V (x : U256) : Nat :=
  x.items.val.foldr (fun (w : Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
def W (x : U256) (i : Nat) : Nat := (x.items.val[i]!).val

theorem items_length (x : U256) : x.items.val.length = 4 := by
  have h := x.items.property
  simpa using h

theorem exists_words (x : U256) :
    ∃ a b c d : Std.U64, x.items.val = [a, b, c, d] := by
  have h := items_length x
  match h' : x.items.val with
  | [a, b, c, d] => exact ⟨a, b, c, d, rfl⟩
  | [] => simp [h'] at h
  | [_] => simp [h'] at h
  | [_, _] => simp [h'] at h
  | [_, _, _] => simp [h'] at h
  | _ :: _ :: _ :: _ :: _ :: _ => simp [h'] at h

theorem V_eq (x : U256) :
    V x = W x 0 + B * W x 1 + B ^ 2 * W x 2 + B ^ 3 * W x 3 := by
  obtain ⟨a, b, c, d, h⟩ := exists_words x
  simp [V, W, B, h]
  ring

theorem W_lt (x : U256) (i : Nat) : W x i < B := by
  unfold W B
  have h := (x.items.val[i]!).hSize
  scalar_tac

theorem W_eq_zero_of_ge (x : U256) {j : Nat} (hj : 4 ≤ j) : W x j = 0 := by
  unfold W
  rw [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_none (by rw [items_length]; omega)]
  rfl

theorem W_index (x : U256) (i : Std.Usize) (hi : i.val < 4) :
    (x.items.val[i.val]'(by rw [items_length]; exact hi)).val = W x i.val := by
  unfold W
  rw [List.getElem!_eq_getElem?_getD,
    List.getElem?_eq_getElem (by rw [items_length]; exact hi)]
  simp

theorem B_pos : 0 < B := by unfold B; positivity

theorem and_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and]

theorem lo_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x
      ⦃ r => r.val = x.val % B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
    math.u256_math.U64_MAX
  step*
  have hcast : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    first | rfl | decide | scalar_tac | simp [core.num.U64.MAX]
  simp only [UScalar.val_and, hcast, and_mask, B]

theorem hi_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x
      ⦃ r => r.val = x.val / B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
    math.u256_math.U64_RESOLUTION
  have _sp0 := @lo_u128_spec
  step*
  simp_all [B, Nat.shiftRight_eq_div_pow]

theorem lo_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x
      ⦃ r => r.val = x.val % B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
    math.u256_math.U64_MAX
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  step*
  have hcast : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    first | rfl | decide | scalar_tac | simp [core.num.U64.MAX]
  have h1 : i1.val = x.val % B := by
    simp only [i1_post, UScalar.val_and, hcast, and_mask, B]
  simp [h1, B]

theorem hi_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x
      ⦃ r => r.val = x.val / B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
    math.u256_math.U64_RESOLUTION
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  step*
  simp_all [B, Nat.shiftRight_eq_div_pow, UScalar.cast_val_eq]
  scalar_tac

theorem or_mul_pow {a b : Nat} (hb : b < 2 ^ 64) :
    a * 2 ^ 64 ||| b = a * 2 ^ 64 + b := by
  rw [show a * 2 ^ 64 = a <<< 64 by simp [Nat.shiftLeft_eq, Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt hb a]

theorem hi_lo_spec (hi lo : Std.U64) :
    math.u256_math.hi_lo hi lo ⦃ r => r.val = hi.val * B + lo.val ⦄ := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  step*
  have h1 : (i1 : Nat) = hi.val * B := by
    rw [i1_post, i_post]
    simp only [U64.cast_U128_val_eq, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt]
    · rfl
    · have hsize : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
      rw [hsize]
      have hhi : hi.val < 2 ^ 64 := by scalar_tac
      nlinarith
  have h2 : (i2 : Nat) = lo.val := by
    rw [i2_post]; simp
  rw [UScalar.val_or, h1, h2]
  show hi.val * 2 ^ 64 ||| lo.val = hi.val * B + lo.val
  rw [or_mul_pow (by scalar_tac)]
  rfl

theorem new_spec (h l : Std.U128) :
    math.u256_math.U256Muldiv.new h l ⦃ y =>
      W y 0 = l.val % B ∧ W y 1 = l.val / B ∧
      W y 2 = h.val % B ∧ W y 3 = h.val / B ∧
      V y = l.val + B ^ 2 * h.val ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  step*
  have hl : l.val % B + B * (l.val / B) = l.val := Nat.mod_add_div l.val B
  have hh : h.val % B + B * (h.val / B) = h.val := Nat.mod_add_div h.val B
  have hB3 : B ^ 3 * (h.val / B) = B ^ 2 * (B * (h.val / B)) := by ring
  have hB2 : B ^ 2 * (h.val % B) + B ^ 2 * (B * (h.val / B)) = B ^ 2 * h.val := by
    rw [← Nat.mul_add, hh]
  simp only [W, V_eq, Array.make_val, List.getElem!_cons_zero,
    List.getElem!_cons_succ]
  refine ⟨i_post, i1_post, i2_post, i3_post, ?_⟩
  rw [i_post, i1_post, i2_post, i3_post]
  omega

theorem copy_spec (x : U256) :
    math.u256_math.U256Muldiv.copy x ⦃ y => y = x ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  step*
  rw [to_slice_mut_back_post, s2_post, s1_post]
  cases x
  simp [Array.from_slice, Array.to_slice]

theorem mul_lt_max {a b : Nat} (ha : a < B) (hb : b < B) :
    a * b ≤ Std.U128.max := by
  have h : a * b < B * B := Nat.mul_lt_mul'' ha hb
  unfold B at h
  scalar_tac

theorem div_lt_B (x : Std.U128) : x.val / B < B := by
  have hx : x.val < B * B := by unfold B; scalar_tac
  exact Nat.div_lt_of_lt_mul hx

theorem mul_u256_spec (v n : Std.U128) :
    math.u256_math.mul_u256 v n ⦃ z => V z = v.val * n.val ⦄ := by
  unfold math.u256_math.mul_u256
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  step*
  · exact mul_lt_max (by rw [i_post]; exact Nat.mod_lt _ B_pos)
      (by rw [i1_post]; exact Nat.mod_lt _ B_pos)
  · exact mul_lt_max (by rw [i_post]; exact Nat.mod_lt _ B_pos)
      (by rw [i2_post]; exact div_lt_B n)
  · exact mul_lt_max (by rw [i3_post]; exact div_lt_B v)
      (by rw [i1_post]; exact Nat.mod_lt _ B_pos)
  · have h1 : (i4 : Nat) < B := by rw [i4_post]; exact div_lt_B c0
    have h2 : (i5 : Nat) < B := by rw [i5_post]; exact Nat.mod_lt _ B_pos
    unfold B at *; scalar_tac
  · have h1 : (i6 : Nat) < 2 * B := by
      rw [i6_post]
      have ha : (i4 : Nat) < B := by rw [i4_post]; exact div_lt_B c0
      have hb : (i5 : Nat) < B := by rw [i5_post]; exact Nat.mod_lt _ B_pos
      omega
    have h2 : (i7 : Nat) < B := by rw [i7_post]; exact Nat.mod_lt _ B_pos
    unfold B at *; scalar_tac
  · exact mul_lt_max (by rw [i3_post]; exact div_lt_B v)
      (by rw [i2_post]; exact div_lt_B n)
  · have h1 : (i10 : Nat) < B * B := by
      rw [i10_post]
      exact Nat.mul_lt_mul'' (by rw [i3_post]; exact div_lt_B v)
        (by rw [i2_post]; exact div_lt_B n)
    have h2 : (i11 : Nat) < B := by rw [i11_post]; exact div_lt_B c1
    have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    have hi3 : i3.val < B := by rw [i3_post]; exact div_lt_B v
    have hi2 : i2.val < B := by rw [i2_post]; exact div_lt_B n
    rw [i10_post] at h1 ⊢
    unfold B at *
    rw [hmax]
    have hi10 : i3.val * i2.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hexp : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by
      norm_num
    rw [hexp] at hi10
    omega
  · have h1 : (i12 : Nat) < B * B + B := by
      rw [i12_post]
      have ha : (i10 : Nat) < B * B := by
        rw [i10_post]
        exact Nat.mul_lt_mul'' (by rw [i3_post]; exact div_lt_B v)
          (by rw [i2_post]; exact div_lt_B n)
      have hb : (i11 : Nat) < B := by rw [i11_post]; exact div_lt_B c1
      omega
    have h2 : (i13 : Nat) < B := by rw [i13_post]; exact div_lt_B a1
    have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    have hi3 : i3.val < B := by rw [i3_post]; exact div_lt_B v
    have hi2 : i2.val < B := by rw [i2_post]; exact div_lt_B n
    have hi10 : i10.val ≤ (B - 1) * (B - 1) := by
      rw [i10_post]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hc1le : c1.val ≤ 3 * B - 4 := by
      have h1 : c1.val = c0.val / B + a1.val % B + b0.val % B := by
        rw [c1_post, i6_post, i7_post, i4_post, i5_post]
      have h2 : c0.val / B ≤ B - 2 := by
        have hc0 : c0.val ≤ (B - 1) * (B - 1) := by
          rw [c0_post, i_post, i1_post]
          exact Nat.mul_le_mul
            (by have := Nat.mod_lt v.val B_pos; omega)
            (by have := Nat.mod_lt n.val B_pos; omega)
        unfold B at *
        omega
      have h3 := Nat.mod_lt a1.val B_pos
      have h4 := Nat.mod_lt b0.val B_pos
      omega
    have hi11 : i11.val ≤ 2 := by
      rw [i11_post]
      unfold B at *
      omega
    have hi13 : i13.val ≤ B - 2 := by
      rw [i13_post]
      have ha1le : a1.val ≤ (B - 1) * (B - 1) := by
        rw [a1_post, i_post, i2_post]
        exact Nat.mul_le_mul
          (by have := Nat.mod_lt v.val B_pos; omega)
          (by have := div_lt_B n; omega)
      unfold B at *
      omega
    rw [i12_post]
    unfold B at *
    rw [hmax]
    have hexp : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by
      norm_num
    rw [hexp] at hi10
    omega
  · have h1 : (i14 : Nat) < B * B + 2 * B := by
      rw [i14_post]
      have ha : (i12 : Nat) < B * B + B := by
        rw [i12_post]
        have ha1 : (i10 : Nat) < B * B := by
          rw [i10_post]
          exact Nat.mul_lt_mul'' (by rw [i3_post]; exact div_lt_B v)
            (by rw [i2_post]; exact div_lt_B n)
        have hb1 : (i11 : Nat) < B := by rw [i11_post]; exact div_lt_B c1
        omega
      have hb : (i13 : Nat) < B := by rw [i13_post]; exact div_lt_B a1
      omega
    have h2 : (i15 : Nat) < B := by rw [i15_post]; exact div_lt_B b0
    have hmax : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
    have hi3 : i3.val < B := by rw [i3_post]; exact div_lt_B v
    have hi2 : i2.val < B := by rw [i2_post]; exact div_lt_B n
    have hi10 : i10.val ≤ (B - 1) * (B - 1) := by
      rw [i10_post]
      exact Nat.mul_le_mul (by omega) (by omega)
    have hc1le : c1.val ≤ 3 * B - 4 := by
      have h1 : c1.val = c0.val / B + a1.val % B + b0.val % B := by
        rw [c1_post, i6_post, i7_post, i4_post, i5_post]
      have h2 : c0.val / B ≤ B - 2 := by
        have hc0 : c0.val ≤ (B - 1) * (B - 1) := by
          rw [c0_post, i_post, i1_post]
          exact Nat.mul_le_mul
            (by have := Nat.mod_lt v.val B_pos; omega)
            (by have := Nat.mod_lt n.val B_pos; omega)
        unfold B at *
        omega
      have h3 := Nat.mod_lt a1.val B_pos
      have h4 := Nat.mod_lt b0.val B_pos
      omega
    have hi11 : i11.val ≤ 2 := by
      rw [i11_post]
      unfold B at *
      omega
    have hi13 : i13.val ≤ B - 2 := by
      rw [i13_post]
      have ha1le : a1.val ≤ (B - 1) * (B - 1) := by
        rw [a1_post, i_post, i2_post]
        exact Nat.mul_le_mul
          (by have := Nat.mod_lt v.val B_pos; omega)
          (by have := div_lt_B n; omega)
      unfold B at *
      omega
    have hi15 : i15.val ≤ B - 2 := by
      rw [i15_post]
      have hb0le : b0.val ≤ (B - 1) * (B - 1) := by
        rw [b0_post, i3_post, i1_post]
        exact Nat.mul_le_mul
          (by have := div_lt_B v; omega)
          (by have := Nat.mod_lt n.val B_pos; omega)
      unfold B at *
      omega
    rw [i14_post, i12_post]
    unfold B at *
    rw [hmax]
    have hexp : (2 ^ 64 - 1) * (2 ^ 64 - 1) = 2 ^ 128 - 2 ^ 65 + 1 := by
      norm_num
    rw [hexp] at hi10
    omega
  · have hv : v.val = v.val % B + B * (v.val / B) :=
      (Nat.mod_add_div v.val B).symm
    have hn : n.val = n.val % B + B * (n.val / B) :=
      (Nat.mod_add_div n.val B).symm
    have hc0 : c0.val = c0.val % B + B * (c0.val / B) :=
      (Nat.mod_add_div c0.val B).symm
    have ha1 : a1.val = a1.val % B + B * (a1.val / B) :=
      (Nat.mod_add_div a1.val B).symm
    have hb0 : b0.val = b0.val % B + B * (b0.val / B) :=
      (Nat.mod_add_div b0.val B).symm
    have hc1 : c1.val = c1.val % B + B * (c1.val / B) :=
      (Nat.mod_add_div c1.val B).symm
    have hc1' : c1.val = c0.val / B + a1.val % B + b0.val % B := by
      rw [c1_post, i6_post, i7_post, i4_post, i5_post]
    have hprod : v.val * n.val =
        (v.val % B) * (n.val % B) +
        B * ((v.val % B) * (n.val / B) + (v.val / B) * (n.val % B)) +
        B ^ 2 * ((v.val / B) * (n.val / B)) := by
      conv_lhs => rw [hv, hn]
      ring
    have hc0' : c0.val = (v.val % B) * (n.val % B) := by
      rw [c0_post, i_post, i1_post]
    have ha1' : a1.val = (v.val % B) * (n.val / B) := by
      rw [a1_post, i_post, i2_post]
    have hb0' : b0.val = (v.val / B) * (n.val % B) := by
      rw [b0_post, i3_post, i1_post]
    have hi32 : i3.val * i2.val = (v.val / B) * (n.val / B) := by
      rw [i3_post, i2_post]
    rw [z_post4, c01_post, c11_post, i8_post, i9_post, i14_post, i15_post,
      i12_post, i13_post, i10_post, i11_post, hi32]
    have key : c1.val % B * B + c0.val % B +
        B ^ 2 * (v.val / B * (n.val / B) + c1.val / B + a1.val / B +
          b0.val / B) =
        c0.val + B * a1.val + B * b0.val +
          B ^ 2 * (v.val / B * (n.val / B)) := by
      have hc1eq : c1.val % B * B + B ^ 2 * (c1.val / B) = B * c1.val := by
        rw [pow_two, Nat.mul_comm (c1.val % B) B, Nat.mul_assoc,
          ← Nat.mul_add, Nat.mod_add_div]
      have e1 : B * c1.val =
          B * (c0.val / B) + B * (a1.val % B) + B * (b0.val % B) := by
        rw [hc1']; ring
      have e3 : B * a1.val = B * (a1.val % B) + B ^ 2 * (a1.val / B) := by
        conv_lhs => rw [ha1]
        ring
      have e4 : B * b0.val = B * (b0.val % B) + B ^ 2 * (b0.val / B) := by
        conv_lhs => rw [hb0]
        ring
      have edist : B ^ 2 * (v.val / B * (n.val / B) + c1.val / B +
            a1.val / B + b0.val / B) =
          B ^ 2 * (v.val / B * (n.val / B)) + B ^ 2 * (c1.val / B) +
            B ^ 2 * (a1.val / B) + B ^ 2 * (b0.val / B) := by ring
      omega
    rw [key, hc0', ha1', hb0', hprod]
    ring

theorem W_update {x : U256} {i : Std.Usize} {hi : i.val < 4} {y : Std.U64}
    {z : U256} (hz : z.items = x.items.set i y) (j : Nat) :
    W z j = if j = i.val then y.val else W x j := by
  unfold W
  rw [hz]
  by_cases hj : j = i.val <;> simp [hj, List.getElem?_set, items_length x, hi]

theorem shift_word_right_spec (x : U256) :
    math.u256_math.U256Muldiv.shift_word_right x ⦃ z =>
      W z 0 = W x 1 ∧ W z 1 = W x 2 ∧ W z 2 = W x 3 ∧ W z 3 = 0 ∧
      V z = V x / B ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_word_right
    math.u256_math.U256Muldiv.shift_word_right_loop math.u256_math.NUM_WORDS
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  step*
  apply loop.spec_decr_nat
    (measure := fun p : core.ops.range.Range Std.Usize × U256 =>
      3 - p.1.start.val)
    (inv := fun p : core.ops.range.Range Std.Usize × U256 =>
      p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      ∀ j, W p.2 j = if j < p.1.start.val then W x (j + 1) else 0)
  · intro p hinv
    obtain ⟨hend, hstart, hW⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_word_right_loop.body
    apply WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec p.1)
    rintro ⟨o, iter1⟩ ⟨ho, hend1⟩
    by_cases hlt : p.1.start.val < p.1.end.val
    · simp only [hlt, if_true] at ho
      obtain ⟨rfl, hstart1⟩ := ho
      have _sp0 := @lo_u128_spec
      have _sp1 := @hi_u128_spec
      have _sp2 := @lo_spec
      have _sp3 := @hi_spec
      have _sp4 := @hi_lo_spec
      have _sp5 := @new_spec
      have _sp6 := @copy_spec
      have _sp7 := @mul_u256_spec
      step*
      refine ⟨by rw [hend1]; exact hend, by omega, fun j => ?_, by omega⟩
      have hupd := W_update (x := p.2) (i := p.1.start)
          (hi := by omega) (y := i2) (z := { items := a })
          (by rw [a_post]) j
      rw [hupd, hW j]
      by_cases hj : j = p.1.start.val
      · simp only [hj, if_true, hstart1,
          show p.1.start.val < p.1.start.val + 1 by omega]
        rw [i2_post, ← i1_post]
        exact W_index x i1 (by omega)
      · by_cases hj2 : j < p.1.start.val
        · simp only [hstart1, hj, if_false, hj2, if_true,
            show j < p.1.start.val + 1 by omega]
        · simp only [hstart1, hj, if_false, hj2,
            show ¬ j < p.1.start.val + 1 by omega]
    · simp only [hlt, if_false] at ho
      obtain ⟨rfl, hstart1⟩ := ho
      have hstart3 : p.1.start.val = 3 := by omega
      have hw0 : W p.2 0 = W x 1 := by
        have h := hW 0; rw [hstart3] at h; simpa using h
      have hw1 : W p.2 1 = W x 2 := by
        have h := hW 1; rw [hstart3] at h; simpa using h
      have hw2 : W p.2 2 = W x 3 := by
        have h := hW 2; rw [hstart3] at h; simpa using h
      have hw3 : W p.2 3 = 0 := by
        have h := hW 3; rw [hstart3, if_neg (by decide)] at h; exact h
      refine (WP.spec_ok _).mpr ⟨hw0, hw1, hw2, hw3, ?_⟩
      have hVx : V x = W x 0 + B * V p.2 := by
        rw [V_eq, V_eq, hw0, hw1, hw2, hw3]; ring
      rw [hVx, Nat.add_mul_div_left _ _ B_pos,
        Nat.div_eq_of_lt (W_lt x 0), Nat.zero_add]
  · refine ⟨by simp [i_post], by simp, fun j => ?_⟩
    by_cases hj : j < 4
    · have hjj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
      rcases hjj with rfl | rfl | rfl | rfl <;>
        simp [result_post, result_post1, result_post2, result_post3]
    · simp [W_eq_zero_of_ge result (j := j) (by omega)]

theorem nat_and_pow_ne_zero (a k : Nat) :
    (a &&& 2 ^ k != 0) = a.testBit k := by
  by_cases hb : a.testBit k = true
  · have hne : a &&& 2 ^ k ≠ 0 := by
      intro h0
      have h2 := congrArg (fun n => n.testBit k) h0
      simp [Nat.testBit_and, hb] at h2
    simp [hne, hb]
  · have hb' : a.testBit k = false := by
      cases h : a.testBit k with
      | true => exact absurd h hb
      | false => rfl
    have h0 : a &&& 2 ^ k = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i = k
      · subst hi; simp [Nat.testBit_and, hb']
      · simp [Nat.testBit_and, Nat.testBit_two_pow, hi,
      show k ≠ i from fun h => hi h.symm]
    simp [h0, hb']

theorem bit_test (t : Std.I32) (a k : Nat) (ht : t.val = a) (ha : a < 2 ^ 31)
    (mask : Std.I32) (hmask : mask.val = 2 ^ k) (hk : k < 31) :
    ((t &&& mask) != 0#i32) = a.testBit k := by
  have hpow : 2 ^ k < 2 ^ 31 :=
    Nat.pow_lt_pow_right (by norm_num) hk
  have hpow' : ((2 ^ k : Nat) : Int) < 2 ^ 31 := by exact_mod_cast hpow
  have htn : t.bv.toNat = a := by
    have h1 : t.bv.toInt = a := ht
    have hlt : t.bv.toNat < 2 ^ 32 := t.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h1
    by_cases hbv : 2 * t.bv.toNat < 4294967296
    · rw [if_pos (by omega : 2 * t.bv.toNat < 2 ^ 32)] at h1; omega
    · rw [if_neg (by omega : ¬ 2 * t.bv.toNat < 2 ^ 32)] at h1; omega
  have hmn : mask.bv.toNat = 2 ^ k := by
    have h1 : mask.bv.toInt = 2 ^ k := hmask
    have hlt : mask.bv.toNat < 2 ^ 32 := mask.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h1
    have hcast : (2 : Int) ^ k = ((2 ^ k : Nat) : Int) := by push_cast; ring
    rw [hcast] at h1
    have hpow'' : ((2 ^ k : Nat) : Int) < 2147483648 := by exact_mod_cast hpow
    by_cases hbv : 2 * mask.bv.toNat < 4294967296
    · rw [if_pos (by omega : 2 * mask.bv.toNat < 2 ^ 32)] at h1
      exact Int.ofNat.inj h1
    · rw [if_neg (by omega : ¬ 2 * mask.bv.toNat < 2 ^ 32)] at h1
      have h2 := congrArg Int.toNat h1
      simp only [Int.toNat_sub, Int.toNat_natCast] at h2
      omega
  have hval : (t &&& mask).bv.toNat = a &&& 2 ^ k := by
    simp [IScalar.bv_and, BitVec.toNat_and, htn, hmn]
  rw [← nat_and_pow_ne_zero a k]
  by_cases hb : (a &&& 2 ^ k) = 0 <;> first | simp [hb] | skip
  · have : (t &&& mask) = 0#i32 := by
      apply IScalar.eq_of_val_eq
      show (t &&& mask).bv.toInt = 0
      rw [BitVec.toInt_eq_toNat_cond, hval, hb]
      rfl
    rw [this]
  · have hne : (t &&& mask) ≠ 0#i32 := by
      intro h
      apply hb
      have h2 : (t &&& mask).bv.toNat = 0 := by
        rw [h]; rfl
      rw [hval] at h2
      exact h2
    rw [show ((t &&& mask) != 0#i32) = true from by simp [hne],
      show ((a &&& 2 ^ k) != 0) = true from by simp [hb]]

theorem abs_spec (t : Std.I32) (hlo : -443636 ≤ t.val) (hneg : t.val < 0) :
    core.num.I32.abs t ⦃ z => z.val = -t.val ∧ z.val.toNat = (-t.val).toNat ⦄ := by
  have hval : ((t.val.natAbs : Nat) : Int) = -t.val :=
    Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)
  unfold core.num.I32.abs IScalar.tryMk IScalar.tryMkOpt
  simp only [hval]
  split_ifs with hb
  · simp only [Result.ofOption, WP.spec_ok]
    have hof : (IScalar.ofIntCore (-t.val)
        (IScalar.check_bounds_imp_inBounds hb)).val = -t.val :=
      I32.ofInt_val_eq (by simp [IScalarTy.numBits]; omega)
    rw [hof]
    exact ⟨rfl, rfl⟩
  · exfalso
    apply hb
    simp [IScalar.check_bounds]
    omega

-- Extra specs for b-031: num_words bound, shift_right 96, mul_shift_96.
-- Inserted after U256.lean, inside namespace B031.

theorem V_of_top_zero {x : U256} (h2 : W x 2 = 0) (h3 : W x 3 = 0) :
    V x = W x 0 + B * W x 1 := by
  rw [V_eq, h2, h3]; ring

theorem W2_eq_zero_of_V_lt {x : U256} (h : V x < B ^ 2) : W x 2 = 0 := by
  by_contra hc
  have h2 : 1 ≤ W x 2 := Nat.one_le_iff_ne_zero.mpr hc
  rw [V_eq] at h
  have hle : B ^ 2 ≤ B ^ 2 * W x 2 :=
    Nat.le_mul_of_pos_right _ (by omega)
  omega

theorem W3_eq_zero_of_V_lt {x : U256} (h : V x < B ^ 2) : W x 3 = 0 := by
  by_contra hc
  have h3 : 1 ≤ W x 3 := Nat.one_le_iff_ne_zero.mpr hc
  rw [V_eq] at h
  have hB : 1 ≤ B := B_pos
  have hle : B ^ 2 ≤ B ^ 3 * W x 3 := by
    calc B ^ 2 = B ^ 2 * 1 := by ring
    _ ≤ B ^ 3 * W x 3 := by
        apply Nat.mul_le_mul _ h3
        calc B ^ 2 = B ^ 2 * 1 := by ring
        _ ≤ B ^ 2 * B := Nat.mul_le_mul_left _ hB
        _ = B ^ 3 := by ring
  omega

theorem rev_range_next_spec
    (p : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize)
      p
    ⦃ (opt : Option Std.Usize)
      (r' : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) =>
      (if p.iter.start.val < p.iter.end.val then
         ∃ i, opt = some i ∧ i.val + 1 = p.iter.end.val ∧
           r'.iter.start = p.iter.start ∧ r'.iter.end.val + 1 = p.iter.end.val
       else
         opt = none ∧ r'.iter = p.iter) ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  have h_lt : ∀ a b : Std.Usize,
      (core.iter.range.StepUsize).partialOrdInst.lt a b =
        ok (decide (a.val < b.val)) := by
    intro a b
    rfl
  by_cases hlt : p.iter.start.val < p.iter.end.val
  · simp only [hlt, if_true]
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp only [bind_ok, h_lt, hlt, decide_true, ↓reduceIte,
      core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked,
      show (1#usize).val ≤ p.iter.end.val from by simp; omega, ↓reduceDIte,
      bind_ok, core.cmp.impls.PartialOrdUsize.lt, hlt]
    refine (WP.spec_ok _).mpr ?_
    refine ⟨_, rfl, by simp only [UScalar.ofNatCore_val_eq]; omega, rfl,
      by simp only [UScalar.ofNatCore_val_eq]; omega⟩
  · simp only [hlt, if_false]
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp only [bind_ok, h_lt,
      show ¬ (p.iter.start.val < p.iter.end.val) from hlt,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    refine (WP.spec_ok _).mpr ?_
    exact ⟨rfl, rfl⟩

theorem num_words_le_two {x : U256} (h2 : W x 2 = 0) (h3 : W x 3 = 0) :
    math.u256_math.U256Muldiv.num_words x ⦃ n => n.val ≤ 2 ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words
    math.u256_math.U256Muldiv.num_words_loop
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  step*
  -- goal: loop over Rev range 0..4
  apply loop.spec_decr_nat
    (measure := fun p : core.iter.adapters.rev.Rev
      (core.ops.range.Range Std.Usize) => p.iter.end.val)
    (inv := fun p : core.iter.adapters.rev.Rev
      (core.ops.range.Range Std.Usize) =>
      p.iter.start.val = 0 ∧ p.iter.end.val ≤ 4 ∧
      ∀ j, 2 ≤ j → j < p.iter.end.val → W x j = 0)
  · intro p hinv
    obtain ⟨hstart, hend, hW⟩ := hinv
    unfold math.u256_math.U256Muldiv.num_words_loop.body
    apply WP.spec_bind (rev_range_next_spec p)
    rintro ⟨o, iter1⟩ ho
    by_cases hlt : p.iter.start.val < p.iter.end.val
    · simp only [hlt, if_true] at ho
      obtain ⟨i, rfl, hi1, hstart1, hend1⟩ := ho
      have _sp0 := @lo_u128_spec
      have _sp1 := @hi_u128_spec
      have _sp2 := @lo_spec
      have _sp3 := @hi_spec
      have _sp4 := @hi_lo_spec
      have _sp5 := @new_spec
      have _sp6 := @copy_spec
      have _sp7 := @mul_u256_spec
      have _sp8 := @shift_word_right_spec
      have _sp9 := @abs_spec
      have _sp10 := @rev_range_next_spec
      step*
      · rename_i hne
        have hi2 : i.val < 2 := by
          by_contra hge
          have hW0 : W x i.val = 0 := hW i.val (by omega) (by omega)
          have hi1 : i1.val = 0 := by
            rw [i1_post]
            exact (W_index x i (by omega)).trans hW0
          simp [hi1] at hne
        omega
    · simp only [hlt, if_false] at ho
      obtain ⟨rfl, hiter⟩ := ho
      simp [WP.spec_ok]
  · refine ⟨by simp [iter_post], ?_, fun j hj2 hjend => ?_⟩
    · simp [iter_post, s_post, items_length]
    · simp [iter_post, s_post, items_length] at hjend
      have hjj : j = 2 ∨ j = 3 := by omega
      rcases hjj with rfl | rfl
      · exact h2
      · exact h3

theorem try_into_u128_ok {x : U256} (h : V x < B ^ 2) :
    math.u256_math.U256Muldiv.try_into_u128 x ⦃ r =>
      ∃ u, r = core.result.Result.Ok u ∧ u.val = V x ⦄ := by
  have h2 := W2_eq_zero_of_V_lt h
  have h3 := W3_eq_zero_of_V_lt h
  unfold math.u256_math.U256Muldiv.try_into_u128
    math.u256_math.U64_RESOLUTION
  apply WP.spec_bind (num_words_le_two h2 h3)
  intro n hn
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  step*
  refine ⟨i6, rfl, ?_⟩
  have hi1 : i1.val = W x 1 := by
    rw [i1_post]; simp [W, items_length]
  have hi4 : i4.val = W x 0 := by
    rw [i4_post]; simp [W, items_length]
  have hi3 : i3.val = W x 1 * B := by
    rw [i3_post, i2_post]
    simp only [U64.cast_U128_val_eq, hi1, Nat.shiftLeft_eq]
    rw [Nat.mod_eq_of_lt]
    · rfl
    · have hsize : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
      rw [hsize]
      have hlt : W x 1 < 2 ^ 64 := W_lt x 1
      nlinarith
  have hi5 : i5.val = W x 0 := by
    rw [i5_post]; simp [hi4]
  rw [i6_post, UScalar.val_or, hi3, hi5, V_of_top_zero h2 h3]
  show W x 1 * 2 ^ 64 ||| W x 0 = W x 0 + B * W x 1
  rw [or_mul_pow (W_lt x 0)]
  unfold B
  ring

theorem or_shift32 {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    a ||| b * 2 ^ 32 = a + b * 2 ^ 32 := by
  rw [Nat.or_comm, Nat.mul_comm b (2 ^ 32),
    ← Nat.two_pow_add_eq_or_of_lt ha b, Nat.add_comm]

-- Shift right by 96 and mul_shift_96, after Extra.lean inside B031.

theorem shift32_mod {w : Nat} : (w <<< 32) % B = (w % 2 ^ 32) * 2 ^ 32 := by
  rw [Nat.shiftLeft_eq]
  have h : B = 2 ^ 32 * 2 ^ 32 := by unfold B; ring
  rw [h, Nat.mul_mod_mul_right]

theorem word_shift32 {a b : Nat} (ha : a < B) (hb : b < B) :
    a / 2 ^ 32 ||| (b <<< 32) % B = a / 2 ^ 32 + (b % 2 ^ 32) * 2 ^ 32 := by
  rw [shift32_mod]
  exact or_shift32 (by unfold B at ha; omega) (Nat.mod_lt _ (by positivity))

theorem shift_right_loop1_spec (y : U256) (e : Std.Usize) (he : e.val = 3)
    (s : Std.U32) (hs : s.val = 32) :
    math.u256_math.U256Muldiv.shift_right_loop1
      ⟨0#usize, e⟩ s y ⦃ z =>
      W z 0 = W y 0 / 2 ^ 32 + (W y 1 % 2 ^ 32) * 2 ^ 32 ∧
      W z 1 = W y 1 / 2 ^ 32 + (W y 2 % 2 ^ 32) * 2 ^ 32 ∧
      W z 2 = W y 2 / 2 ^ 32 + (W y 3 % 2 ^ 32) * 2 ^ 32 ∧
      W z 3 = W y 3 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat
    (measure := fun p : core.ops.range.Range Std.Usize × U256 =>
      3 - p.1.start.val)
    (inv := fun p : core.ops.range.Range Std.Usize × U256 =>
      p.1.end.val = 3 ∧ p.1.start.val ≤ 3 ∧
      ∀ j, W p.2 j = if j < p.1.start.val then
        W y j / 2 ^ 32 + (W y (j + 1) % 2 ^ 32) * 2 ^ 32 else W y j)
  · intro p hinv
    obtain ⟨hend, hstart, hW⟩ := hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop1.body
      math.u256_math.U64_RESOLUTION
    apply WP.spec_bind
      (core.iter.range.IteratorRange.next_Usize_spec p.1)
    rintro ⟨o, iter1⟩ ⟨ho, hend1⟩
    by_cases hlt : p.1.start.val < p.1.end.val
    · simp only [hlt, if_true] at ho
      obtain ⟨rfl, hstart1⟩ := ho
      have _sp0 := @lo_u128_spec
      have _sp1 := @hi_u128_spec
      have _sp2 := @lo_spec
      have _sp3 := @hi_spec
      have _sp4 := @hi_lo_spec
      have _sp5 := @new_spec
      have _sp6 := @copy_spec
      have _sp7 := @mul_u256_spec
      have _sp8 := @shift_word_right_spec
      have _sp9 := @abs_spec
      have _sp10 := @rev_range_next_spec
      step*
      refine ⟨by rw [hend1]; exact hend, by omega, fun j => ?_, by omega⟩
      have hi1 : i1.val = W y p.1.start.val := by
        rw [i1_post]
        have h := hW p.1.start.val
        simp only [lt_irrefl, if_false] at h
        exact (W_index p.2 p.1.start (by omega)).trans h
      have hi4 : i4.val = W y (p.1.start.val + 1) := by
        rw [i4_post]
        have h := hW (p.1.start.val + 1)
        simp only [show ¬ p.1.start.val + 1 < p.1.start.val by omega,
          if_false] at h
        have h' : W p.2 i3.val = W y (p.1.start.val + 1) := by
          rw [i3_post]; exact h
        exact (W_index p.2 i3 (by omega)).trans h'
      have hi7 : i7.val =
          W y p.1.start.val / 2 ^ 32 +
            (W y (p.1.start.val + 1) % 2 ^ 32) * 2 ^ 32 := by
        rw [i7_post, UScalar.val_or, i2_post, i6_post, i5_post, hi1, hi4, hs]
        simp only [Nat.shiftRight_eq_div_pow]
        show W y p.1.start.val / 2 ^ 32 |||
            (W y (p.1.start.val + 1) <<< (64 - 32)) % U64.size = _
        rw [show (64 - 32 : Nat) = 32 by norm_num,
          show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
        exact word_shift32 (W_lt y _) (W_lt y _)
      have hupd := W_update (x := p.2) (i := p.1.start)
        (hi := by omega) (y := i7) (z := { items := a })
        (by rw [a_post]) j
      rw [hupd, hW j]
      by_cases hj : j = p.1.start.val
      · simp [hj, hstart1, hi7]
      · by_cases hj2 : j < p.1.start.val
        · simp only [hstart1, hj, if_false, hj2, if_true,
            show j < p.1.start.val + 1 by omega]
        · simp only [hstart1, hj, if_false, hj2,
            show ¬ j < p.1.start.val + 1 by omega]
    · simp only [hlt, if_false] at ho
      obtain ⟨rfl, hstart1⟩ := ho
      have hstart3 : p.1.start.val = 3 := by omega
      have hw : ∀ j, j < 3 → W p.2 j =
          W y j / 2 ^ 32 + (W y (j + 1) % 2 ^ 32) * 2 ^ 32 := by
        intro j hj
        have h := hW j
        rw [hstart3] at h
        rwa [if_pos hj] at h
      have hw3 : W p.2 3 = W y 3 := by
        have h := hW 3
        rw [hstart3] at h
        simpa using h
      exact (WP.spec_ok _).mpr ⟨hw 0 (by omega), hw 1 (by omega), hw 2 (by omega), hw3⟩
  · refine ⟨by simp [he], by simp, fun j => ?_⟩
    simp

theorem shift_right_loop0_spec (y : U256) :
    math.u256_math.U256Muldiv.shift_right_loop0 96#u32 y ⦃ p =>
      p.1.val = 32 ∧ V p.2 = V y / B ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat
    (measure := fun p : Std.U32 × U256 => p.1.val)
    (inv := fun p : Std.U32 × U256 =>
      (p.1.val = 96 ∧ p.2 = y) ∨ (p.1.val = 32 ∧ V p.2 = V y / B))
  · intro p hinv
    unfold math.u256_math.U256Muldiv.shift_right_loop0.body
      math.u256_math.U64_RESOLUTION
    have _sp0 := @lo_u128_spec
    have _sp1 := @hi_u128_spec
    have _sp2 := @lo_spec
    have _sp3 := @hi_spec
    have _sp4 := @hi_lo_spec
    have _sp5 := @new_spec
    have _sp6 := @copy_spec
    have _sp7 := @mul_u256_spec
    have _sp8 := @shift_word_right_spec
    have _sp9 := @abs_spec
    have _sp10 := @rev_range_next_spec
    step*
    all_goals
      rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
  · exact Or.inl ⟨rfl, rfl⟩

theorem shift_right_96_spec (x : U256) :
    math.u256_math.U256Muldiv.shift_right x 96#u32 ⦃ z =>
      V z = V x / 2 ^ 96 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
    math.u256_math.U64_RESOLUTION math.u256_math.NUM_WORDS
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  apply WP.spec_bind
    (shift_right_loop1_spec result1 i2 (by omega) shift_amount1
      shift_amount1_post)
  rintro result2 ⟨hr0, hr1, hr2, hr3⟩
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  have hi3 : i3.val = W result1 3 := by
    rw [i3_post]
    exact (W_index result2 3#usize (by simp)).trans hr3
  have hi4 : i4.val = W result1 3 / 2 ^ 32 := by
    rw [i4_post, hi3, shift_amount1_post]
    simp [Nat.shiftRight_eq_div_pow]
  have hfin : ∀ j, W { items := a } j =
      if j = 3 then W result1 3 / 2 ^ 32 else W result2 j := by
    intro j
    have hupd := W_update (x := result2) (i := 3#usize) (hi := by simp)
      (y := i4) (z := { items := a }) (by rw [a_post]) j
    rw [hupd, hi4]
    by_cases hj : j = 3 <;> simp [hj]
  have hkey : 2 ^ 32 * V { items := a } + W result1 0 % 2 ^ 32 =
      V result1 := by
    rw [V_eq, V_eq, hfin 0, hfin 1, hfin 2, hfin 3, hr0, hr1, hr2]
    simp only [show ¬ (0 : Nat) = 3 by norm_num,
      show ¬ (1 : Nat) = 3 by norm_num, show ¬ (2 : Nat) = 3 by norm_num,
      if_false, if_true]
    have h0 := Nat.mod_add_div (W result1 0) (2 ^ 32)
    have h1 := Nat.mod_add_div (W result1 1) (2 ^ 32)
    have h2 := Nat.mod_add_div (W result1 2) (2 ^ 32)
    have h3 := Nat.mod_add_div (W result1 3) (2 ^ 32)
    unfold B
    nlinarith [h0, h1, h2, h3]
  have hdiv : V { items := a } = V result1 / 2 ^ 32 := by
    have hmod : W result1 0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    omega
  rw [hdiv, shift_amount1_post1, result_post, Nat.div_div_eq_div_mul]
  congr 1

theorem mul_shift_96_spec (n0 n1 : Std.U128)
    (h : n0.val * n1.val / 2 ^ 96 < 2 ^ 128) :
    math.tick_math.mul_shift_96 n0 n1 ⦃ r =>
      r.val = n0.val * n1.val / 2 ^ 96 ⦄ := by
  unfold math.tick_math.mul_shift_96
  apply WP.spec_bind (mul_u256_spec n0 n1)
  intro um hum
  apply WP.spec_bind (shift_right_96_spec um)
  intro um1 hum1
  have hlt : V um1 < B ^ 2 := by
    rw [hum1, hum]
    unfold B
    have : (2 ^ 64 : Nat) ^ 2 = 2 ^ 128 := by ring
    omega
  apply WP.spec_bind (try_into_u128_ok hlt)
  rintro r ⟨u, rfl, hu⟩
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step* <;> simp [hu, hum1, hum]


theorem runStep_snoc {S t : Nat} {l : List (Nat × Nat)} {k c x : Nat} :
    runStep S t (l ++ [(k, c)]) x =
      if t.testBit k then runStep S t l x * c / S else runStep S t l x := by
  rw [runStep_append]
  simp [runStep]

theorem spec_ok_exists {α : Type} {m : Aeneas.Std.Result α} {p : α → Prop}
    (h : Aeneas.Std.WP.spec m p) : ∃ z, m = Aeneas.Std.Result.ok z ∧ p z := by
  cases m with
  | ret z => exact ⟨z, rfl, (Aeneas.Std.WP.spec_ok z).mp h⟩
  | vis e k => exact absurd h (by simp [Aeneas.Std.WP.spec_vis])
  | div => exact absurd h (by simp [Aeneas.Std.WP.spec_div])

theorem pos_init_step {tick : Std.I32} {a : Nat} {C0 C1 : Std.U128}
    {rest : Std.U128 → Result Std.U128} {post : Std.U128 → Prop}
    (htick : tick.val = a) (ha : a < 2 ^ 31)
    (hrest : ∀ r, r.val = (if a.testBit 0 then C0.val else C1.val) →
      rest r ⦃ post ⦄) :
    (do let i ← lift (tick &&& 1#i32)
        let ratio ← if (i != 0#i32) = true then ok C0 else ok C1
        rest ratio) ⦃ post ⦄ := by
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  have hi : i = tick &&& 1#i32 := IScalar.eq_of_val_eq i_post
  have hcond : (i != 0#i32) = a.testBit 0 := by
    rw [hi]
    exact bit_test tick a 0 htick ha 1#i32 (by decide) (by omega)
  by_cases hb : a.testBit 0 <;> simp [hcond, hb]
  · exact hrest C0 (by simp [hb])
  · exact hrest C1 (by simp [hb])

theorem pos_step {tick : Std.I32} {a k : Nat} {mask : Std.I32} {C' : Std.U128}
    {ratio : Std.U128} {rest : Std.U128 → Result Std.U128}
    {post : Std.U128 → Prop}
    (htick : tick.val = a) (ha : a < 2 ^ 31) (hmask : mask.val = 2 ^ k)
    (hk : k < 31)
    (hbound : a.testBit k = true → ratio.val * C'.val / 2 ^ 96 < 2 ^ 128)
    (hrest : ∀ r, r.val =
        (if a.testBit k then ratio.val * C'.val / 2 ^ 96 else ratio.val) →
      rest r ⦃ post ⦄) :
    (do let i ← lift (tick &&& mask)
        let ratio1 ← if i != 0#i32
          then math.tick_math.mul_shift_96 ratio C' else ok ratio
        rest ratio1) ⦃ post ⦄ := by
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  have hi : i = tick &&& mask := IScalar.eq_of_val_eq i_post
  have hcond : (i != 0#i32) = a.testBit k := by
    rw [hi]
    exact bit_test tick a k htick ha mask hmask hk
  by_cases hb : a.testBit k <;> simp only [hcond, hb,
    Bool.false_eq_true, if_true, if_false]
  · apply WP.spec_bind (mul_shift_96_spec ratio C' (hbound hb))
    intro r hr
    exact hrest r (by simp [hb, hr])
  · simp only [bind_ok]
    exact hrest ratio (by simp [hb])

theorem neg_init_step {tick : Std.I32} {a : Nat} {C0 C1 : Std.U128}
    {rest : Std.U128 → Result Std.U128} {post : Std.U128 → Prop}
    (htick : tick.val = a) (ha : a < 2 ^ 31)
    (hrest : ∀ r, r.val = (if a.testBit 0 then C0.val else C1.val) →
      rest r ⦃ post ⦄) :
    (do let i ← lift (tick &&& 1#i32)
        let ratio ← if (i != 0#i32) = true then ok C0 else ok C1
        rest ratio) ⦃ post ⦄ :=
  pos_init_step htick ha hrest

theorem neg_step {tick : Std.I32} {a k : Nat} {mask : Std.I32} {C' : Std.U128}
    {ratio : Std.U128} {rest : Std.U128 → Result Std.U128}
    {post : Std.U128 → Prop}
    (htick : tick.val = a) (ha : a < 2 ^ 31) (hmask : mask.val = 2 ^ k)
    (hk : k < 31) (hbound : ratio.val * C'.val < 2 ^ 128)
    (hrest : ∀ r, r.val =
        (if a.testBit k then ratio.val * C'.val / 2 ^ 64 else ratio.val) →
      rest r ⦃ post ⦄) :
    (do let i ← lift (tick &&& mask)
        let ratio1 ← if i != 0#i32
          then do let i2 ← ratio * C'
                  i2 >>> 64#i32
          else ok ratio
        rest ratio1) ⦃ post ⦄ := by
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  have hi : i = tick &&& mask := IScalar.eq_of_val_eq i_post
  have hcond : (i != 0#i32) = a.testBit k := by
    rw [hi]
    exact bit_test tick a k htick ha mask hmask hk
  by_cases hb : a.testBit k <;> simp only [hcond, hb,
    Bool.false_eq_true, if_true, if_false]
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  · step*
    all_goals first
      | (apply hrest; simp [hb, Nat.shiftRight_eq_div_pow])
      | skip
  · simp only [bind_ok]
    exact hrest ratio (by simp [hb])


theorem pos_spec (tick : Std.I32) (h0 : 0 ≤ tick.val) (hhi : tick.val ≤ 443636) :
    math.tick_math.get_sqrt_price_positive_tick tick ⦃ z =>
      z.val = runStep (2 ^ 96) tick.val.toNat posPairs (2 ^ 96) / 2 ^ 32 ⦄ := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  set a := tick.val.toNat with ha_def
  have htick : tick.val = a := by simp [ha_def, Int.toNat_of_nonneg h0]
  have ha31 : a < 2 ^ 31 := by omega
  have ha443 : a ≤ 443636 := by omega
  apply pos_init_step (tick := tick) (C0 := 79232123823359799118286999567#u128) (C1 := 79228162514264337593543950336#u128) htick ha31
  intro ratio hratio
  have hr0 : ratio.val = runStep (2 ^ 96) a [(0, 79232123823359799118286999567)] (2 ^ 96) := by
    rw [hratio]
    by_cases hb : a.testBit 0 <;> simp [runStep, hb]


  apply pos_step htick ha31 (k := 1) (mask := 2#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio.val * 79236085330515764027303304731 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567)] ++ [(1, 79236085330515764027303304731)]) (2 ^ 96) := by
      rw [hr0, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567)] ++ [(1, 79236085330515764027303304731)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567)] ++ [(1, 79236085330515764027303304731)]) ++ [(2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567)] ++ [(1, 79236085330515764027303304731)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio1 hratio1
  have hr1 : ratio1.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] (2 ^ 96) := by
    rw [hratio1, hr0]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] = [(0, 79232123823359799118286999567)] ++ [(1, 79236085330515764027303304731)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 1 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 2) (mask := 4#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio1.val * 79244008939048815603706035061 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] ++ [(2, 79244008939048815603706035061)]) (2 ^ 96) := by
      rw [hr1, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] ++ [(2, 79244008939048815603706035061)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] ++ [(2, 79244008939048815603706035061)]) ++ [(3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] ++ [(2, 79244008939048815603706035061)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio2 hratio2
  have hr2 : ratio2.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] (2 ^ 96) := by
    rw [hratio2, hr1]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731)] ++ [(2, 79244008939048815603706035061)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 2 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 3) (mask := 8#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio2.val * 79259858533276714757314932305 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] ++ [(3, 79259858533276714757314932305)]) (2 ^ 96) := by
      rw [hr2, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] ++ [(3, 79259858533276714757314932305)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] ++ [(3, 79259858533276714757314932305)]) ++ [(4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] ++ [(3, 79259858533276714757314932305)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio3 hratio3
  have hr3 : ratio3.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] (2 ^ 96) := by
    rw [hratio3, hr2]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061)] ++ [(3, 79259858533276714757314932305)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 3 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 4) (mask := 16#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio3.val * 79291567232598584799939703904 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] ++ [(4, 79291567232598584799939703904)]) (2 ^ 96) := by
      rw [hr3, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] ++ [(4, 79291567232598584799939703904)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] ++ [(4, 79291567232598584799939703904)]) ++ [(5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] ++ [(4, 79291567232598584799939703904)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio4 hratio4
  have hr4 : ratio4.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] (2 ^ 96) := by
    rw [hratio4, hr3]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305)] ++ [(4, 79291567232598584799939703904)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 4 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 5) (mask := 32#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio4.val * 79355022692464371645785046466 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] ++ [(5, 79355022692464371645785046466)]) (2 ^ 96) := by
      rw [hr4, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] ++ [(5, 79355022692464371645785046466)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] ++ [(5, 79355022692464371645785046466)]) ++ [(6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] ++ [(5, 79355022692464371645785046466)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio5 hratio5
  have hr5 : ratio5.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] (2 ^ 96) := by
    rw [hratio5, hr4]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904)] ++ [(5, 79355022692464371645785046466)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 5 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 6) (mask := 64#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio5.val * 79482085999252804386437311141 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] ++ [(6, 79482085999252804386437311141)]) (2 ^ 96) := by
      rw [hr5, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] ++ [(6, 79482085999252804386437311141)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] ++ [(6, 79482085999252804386437311141)]) ++ [(7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] ++ [(6, 79482085999252804386437311141)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio6 hratio6
  have hr6 : ratio6.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] (2 ^ 96) := by
    rw [hratio6, hr5]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466)] ++ [(6, 79482085999252804386437311141)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 6 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 7) (mask := 128#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio6.val * 79736823300114093921829183326 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] ++ [(7, 79736823300114093921829183326)]) (2 ^ 96) := by
      rw [hr6, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] ++ [(7, 79736823300114093921829183326)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] ++ [(7, 79736823300114093921829183326)]) ++ [(8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] ++ [(7, 79736823300114093921829183326)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio7 hratio7
  have hr7 : ratio7.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] (2 ^ 96) := by
    rw [hratio7, hr6]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141)] ++ [(7, 79736823300114093921829183326)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 7 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 8) (mask := 256#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio7.val * 80248749790819932309965073892 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] ++ [(8, 80248749790819932309965073892)]) (2 ^ 96) := by
      rw [hr7, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] ++ [(8, 80248749790819932309965073892)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] ++ [(8, 80248749790819932309965073892)]) ++ [(9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] ++ [(8, 80248749790819932309965073892)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio8 hratio8
  have hr8 : ratio8.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] (2 ^ 96) := by
    rw [hratio8, hr7]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326)] ++ [(8, 80248749790819932309965073892)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 8 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 9) (mask := 512#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio8.val * 81282483887344747381513967011 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] ++ [(9, 81282483887344747381513967011)]) (2 ^ 96) := by
      rw [hr8, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] ++ [(9, 81282483887344747381513967011)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] ++ [(9, 81282483887344747381513967011)]) ++ [(10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] ++ [(9, 81282483887344747381513967011)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio9 hratio9
  have hr9 : ratio9.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] (2 ^ 96) := by
    rw [hratio9, hr8]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892)] ++ [(9, 81282483887344747381513967011)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 9 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 10) (mask := 1024#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio9.val * 83390072131320151908154831281 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] ++ [(10, 83390072131320151908154831281)]) (2 ^ 96) := by
      rw [hr9, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] ++ [(10, 83390072131320151908154831281)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] ++ [(10, 83390072131320151908154831281)]) ++ [(11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] ++ [(10, 83390072131320151908154831281)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio10 hratio10
  have hr10 : ratio10.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] (2 ^ 96) := by
    rw [hratio10, hr9]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011)] ++ [(10, 83390072131320151908154831281)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 10 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 11) (mask := 2048#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio10.val * 87770609709833776024991924138 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] ++ [(11, 87770609709833776024991924138)]) (2 ^ 96) := by
      rw [hr10, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] ++ [(11, 87770609709833776024991924138)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] ++ [(11, 87770609709833776024991924138)]) ++ [(12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] ++ [(11, 87770609709833776024991924138)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio11 hratio11
  have hr11 : ratio11.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] (2 ^ 96) := by
    rw [hratio11, hr10]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281)] ++ [(11, 87770609709833776024991924138)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 11 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 12) (mask := 4096#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio11.val * 97234110755111693312479820773 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] ++ [(12, 97234110755111693312479820773)]) (2 ^ 96) := by
      rw [hr11, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] ++ [(12, 97234110755111693312479820773)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] ++ [(12, 97234110755111693312479820773)]) ++ [(13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] ++ [(12, 97234110755111693312479820773)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio12 hratio12
  have hr12 : ratio12.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] (2 ^ 96) := by
    rw [hratio12, hr11]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138)] ++ [(12, 97234110755111693312479820773)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 12 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 13) (mask := 8192#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio12.val * 119332217159966728226237229890 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] ++ [(13, 119332217159966728226237229890)]) (2 ^ 96) := by
      rw [hr12, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] ++ [(13, 119332217159966728226237229890)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] ++ [(13, 119332217159966728226237229890)]) ++ [(14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] ++ [(13, 119332217159966728226237229890)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio13 hratio13
  have hr13 : ratio13.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] (2 ^ 96) := by
    rw [hratio13, hr12]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773)] ++ [(13, 119332217159966728226237229890)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 13 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 14) (mask := 16384#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio13.val * 179736315981702064433883588727 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] ++ [(14, 179736315981702064433883588727)]) (2 ^ 96) := by
      rw [hr13, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] ++ [(14, 179736315981702064433883588727)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] ++ [(14, 179736315981702064433883588727)]) ++ [(15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] ++ [(14, 179736315981702064433883588727)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio14 hratio14
  have hr14 : ratio14.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] (2 ^ 96) := by
    rw [hratio14, hr13]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890)] ++ [(14, 179736315981702064433883588727)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 14 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 15) (mask := 32768#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio14.val * 407748233172238350107850275304 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] ++ [(15, 407748233172238350107850275304)]) (2 ^ 96) := by
      rw [hr14, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] ++ [(15, 407748233172238350107850275304)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] ++ [(15, 407748233172238350107850275304)]) ++ [(16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] ++ [(15, 407748233172238350107850275304)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio15 hratio15
  have hr15 : ratio15.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] (2 ^ 96) := by
    rw [hratio15, hr14]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727)] ++ [(15, 407748233172238350107850275304)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 15 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 16) (mask := 65536#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio15.val * 2098478828474011932436660412517 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96) := by
      rw [hr15, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] ++ [(16, 2098478828474011932436660412517)]) ++ [(17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio16 hratio16
  have hr16 : ratio16.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] (2 ^ 96) := by
    rw [hratio16, hr15]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304)] ++ [(16, 2098478828474011932436660412517)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 16 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 17) (mask := 131072#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio16.val * 55581415166113811149459800483533 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96) := by
      rw [hr16, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a [(18, 38992368544603139932233054999993551)]
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] ++ [(17, 55581415166113811149459800483533)]) ++ [(18, 38992368544603139932233054999993551)] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [(18, 38992368544603139932233054999993551)])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio17 hratio17
  have hr17 : ratio17.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] (2 ^ 96) := by
    rw [hratio17, hr16]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517)] ++ [(17, 55581415166113811149459800483533)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 17 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply pos_step htick ha31 (k := 18) (mask := 262144#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio17.val * 38992368544603139932233054999993551 / 2 ^ 96 =
        runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96) := by
      rw [hr17, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a []
          (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] ++ [(18, 38992368544603139932233054999993551)]) ++ [] from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := [])
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ([(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio18 hratio18
  have hr18 : ratio18.val =
      runStep (2 ^ 96) a [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] (2 ^ 96) := by
    rw [hratio18, hr17]
    rw [show [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533), (18, 38992368544603139932233054999993551)] = [(0, 79232123823359799118286999567), (1, 79236085330515764027303304731), (2, 79244008939048815603706035061), (3, 79259858533276714757314932305), (4, 79291567232598584799939703904), (5, 79355022692464371645785046466), (6, 79482085999252804386437311141), (7, 79736823300114093921829183326), (8, 80248749790819932309965073892), (9, 81282483887344747381513967011), (10, 83390072131320151908154831281), (11, 87770609709833776024991924138), (12, 97234110755111693312479820773), (13, 119332217159966728226237229890), (14, 179736315981702064433883588727), (15, 407748233172238350107850275304), (16, 2098478828474011932436660412517), (17, 55581415166113811149459800483533)] ++ [(18, 38992368544603139932233054999993551)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 18 <;> simp [hb, UScalar.ofNatCore_val_eq]


  clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14
    hr15 hr16 hr17 hratio hratio1 hratio2 hratio3 hratio4 hratio5 hratio6
    hratio7 hratio8 hratio9 hratio10 hratio11 hratio12 hratio13 hratio14
    hratio15 hratio16 hratio17 hratio18
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  step*
  · rw [z_post, Nat.shiftRight_eq_div_pow, hr18]
    rfl


theorem neg_spec (tick : Std.I32) (hlo : -443636 ≤ tick.val)
    (hneg : tick.val < 0) :
    math.tick_math.get_sqrt_price_negative_tick tick ⦃ z =>
      z.val = runStep (2 ^ 64) (-tick.val).toNat negPairs (2 ^ 64) ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  apply WP.spec_bind (abs_spec tick hlo hneg)
  intro abs_tick habs
  set a := (-tick.val).toNat with ha_def
  have htick : abs_tick.val = a := by
    rw [habs.1]
    simp [ha_def, Int.toNat_of_nonneg (by omega : (0:Int) ≤ -tick.val)]
  have ha31 : a < 2 ^ 31 := by omega
  have ha443 : a ≤ 443636 := by omega
  apply neg_init_step (tick := abs_tick) (C0 := 18445821805675392311#u128) (C1 := 18446744073709551616#u128) htick ha31
  intro ratio hratio
  have hr0 : ratio.val = runStep (2 ^ 64) a [(0, 18445821805675392311)] (2 ^ 64) := by
    rw [hratio]
    by_cases hb : a.testBit 0 <;> simp [runStep, hb]


  apply neg_step htick ha31 (k := 1) (mask := 2#i32) (C' := 18444899583751176498#u128) (by decide) (by omega)
  · have hle : ratio.val ≤ 2 ^ 64 := by
      rw [hr0]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18444899583751176498 : Nat) < 2 ^ 64 := by decide
    show ratio.val * 18444899583751176498 < 2 ^ 128
    calc ratio.val * 18444899583751176498 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio1 hratio1
  have hr1 : ratio1.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498)] (2 ^ 64) := by
    rw [hratio1, hr0]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498)] = [(0, 18445821805675392311)] ++ [(1, 18444899583751176498)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 1 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 2) (mask := 4#i32) (C' := 18443055278223354162#u128) (by decide) (by omega)
  · have hle : ratio1.val ≤ 2 ^ 64 := by
      rw [hr1]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18443055278223354162 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio1.val * 18443055278223354162 < 2 ^ 128
    calc ratio1.val * 18443055278223354162 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio2 hratio2
  have hr2 : ratio2.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162)] (2 ^ 64) := by
    rw [hratio2, hr1]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162)] = [(0, 18445821805675392311), (1, 18444899583751176498)] ++ [(2, 18443055278223354162)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 2 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 3) (mask := 8#i32) (C' := 18439367220385604838#u128) (by decide) (by omega)
  · have hle : ratio2.val ≤ 2 ^ 64 := by
      rw [hr2]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18439367220385604838 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio2.val * 18439367220385604838 < 2 ^ 128
    calc ratio2.val * 18439367220385604838 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio3 hratio3
  have hr3 : ratio3.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838)] (2 ^ 64) := by
    rw [hratio3, hr2]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162)] ++ [(3, 18439367220385604838)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 3 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 4) (mask := 16#i32) (C' := 18431993317065449817#u128) (by decide) (by omega)
  · have hle : ratio3.val ≤ 2 ^ 64 := by
      rw [hr3]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18431993317065449817 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio3.val * 18431993317065449817 < 2 ^ 128
    calc ratio3.val * 18431993317065449817 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio4 hratio4
  have hr4 : ratio4.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817)] (2 ^ 64) := by
    rw [hratio4, hr3]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838)] ++ [(4, 18431993317065449817)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 4 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 5) (mask := 32#i32) (C' := 18417254355718160513#u128) (by decide) (by omega)
  · have hle : ratio4.val ≤ 2 ^ 64 := by
      rw [hr4]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18417254355718160513 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio4.val * 18417254355718160513 < 2 ^ 128
    calc ratio4.val * 18417254355718160513 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio5 hratio5
  have hr5 : ratio5.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513)] (2 ^ 64) := by
    rw [hratio5, hr4]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817)] ++ [(5, 18417254355718160513)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 5 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 6) (mask := 64#i32) (C' := 18387811781193591352#u128) (by decide) (by omega)
  · have hle : ratio5.val ≤ 2 ^ 64 := by
      rw [hr5]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18387811781193591352 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio5.val * 18387811781193591352 < 2 ^ 128
    calc ratio5.val * 18387811781193591352 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio6 hratio6
  have hr6 : ratio6.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352)] (2 ^ 64) := by
    rw [hratio6, hr5]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513)] ++ [(6, 18387811781193591352)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 6 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 7) (mask := 128#i32) (C' := 18329067761203520168#u128) (by decide) (by omega)
  · have hle : ratio6.val ≤ 2 ^ 64 := by
      rw [hr6]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18329067761203520168 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio6.val * 18329067761203520168 < 2 ^ 128
    calc ratio6.val * 18329067761203520168 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio7 hratio7
  have hr7 : ratio7.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168)] (2 ^ 64) := by
    rw [hratio7, hr6]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352)] ++ [(7, 18329067761203520168)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 7 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 8) (mask := 256#i32) (C' := 18212142134806087854#u128) (by decide) (by omega)
  · have hle : ratio7.val ≤ 2 ^ 64 := by
      rw [hr7]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18212142134806087854 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio7.val * 18212142134806087854 < 2 ^ 128
    calc ratio7.val * 18212142134806087854 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio8 hratio8
  have hr8 : ratio8.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854)] (2 ^ 64) := by
    rw [hratio8, hr7]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168)] ++ [(8, 18212142134806087854)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 8 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 9) (mask := 512#i32) (C' := 17980523815641551639#u128) (by decide) (by omega)
  · have hle : ratio8.val ≤ 2 ^ 64 := by
      rw [hr8]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (17980523815641551639 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio8.val * 17980523815641551639 < 2 ^ 128
    calc ratio8.val * 17980523815641551639 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio9 hratio9
  have hr9 : ratio9.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639)] (2 ^ 64) := by
    rw [hratio9, hr8]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854)] ++ [(9, 17980523815641551639)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 9 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 10) (mask := 1024#i32) (C' := 17526086738831147013#u128) (by decide) (by omega)
  · have hle : ratio9.val ≤ 2 ^ 64 := by
      rw [hr9]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (17526086738831147013 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio9.val * 17526086738831147013 < 2 ^ 128
    calc ratio9.val * 17526086738831147013 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio10 hratio10
  have hr10 : ratio10.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013)] (2 ^ 64) := by
    rw [hratio10, hr9]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639)] ++ [(10, 17526086738831147013)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 10 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 11) (mask := 2048#i32) (C' := 16651378430235024244#u128) (by decide) (by omega)
  · have hle : ratio10.val ≤ 2 ^ 64 := by
      rw [hr10]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (16651378430235024244 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio10.val * 16651378430235024244 < 2 ^ 128
    calc ratio10.val * 16651378430235024244 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio11 hratio11
  have hr11 : ratio11.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244)] (2 ^ 64) := by
    rw [hratio11, hr10]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013)] ++ [(11, 16651378430235024244)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 11 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 12) (mask := 4096#i32) (C' := 15030750278693429944#u128) (by decide) (by omega)
  · have hle : ratio11.val ≤ 2 ^ 64 := by
      rw [hr11]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (15030750278693429944 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio11.val * 15030750278693429944 < 2 ^ 128
    calc ratio11.val * 15030750278693429944 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio12 hratio12
  have hr12 : ratio12.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944)] (2 ^ 64) := by
    rw [hratio12, hr11]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244)] ++ [(12, 15030750278693429944)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 12 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 13) (mask := 8192#i32) (C' := 12247334978882834399#u128) (by decide) (by omega)
  · have hle : ratio12.val ≤ 2 ^ 64 := by
      rw [hr12]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (12247334978882834399 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio12.val * 12247334978882834399 < 2 ^ 128
    calc ratio12.val * 12247334978882834399 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio13 hratio13
  have hr13 : ratio13.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399)] (2 ^ 64) := by
    rw [hratio13, hr12]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944)] ++ [(13, 12247334978882834399)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 13 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 14) (mask := 16384#i32) (C' := 8131365268884726200#u128) (by decide) (by omega)
  · have hle : ratio13.val ≤ 2 ^ 64 := by
      rw [hr13]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (8131365268884726200 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio13.val * 8131365268884726200 < 2 ^ 128
    calc ratio13.val * 8131365268884726200 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio14 hratio14
  have hr14 : ratio14.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200)] (2 ^ 64) := by
    rw [hratio14, hr13]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399)] ++ [(14, 8131365268884726200)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 14 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 15) (mask := 32768#i32) (C' := 3584323654723342297#u128) (by decide) (by omega)
  · have hle : ratio14.val ≤ 2 ^ 64 := by
      rw [hr14]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (3584323654723342297 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio14.val * 3584323654723342297 < 2 ^ 128
    calc ratio14.val * 3584323654723342297 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio15 hratio15
  have hr15 : ratio15.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297)] (2 ^ 64) := by
    rw [hratio15, hr14]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200)] ++ [(15, 3584323654723342297)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 15 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 16) (mask := 65536#i32) (C' := 696457651847595233#u128) (by decide) (by omega)
  · have hle : ratio15.val ≤ 2 ^ 64 := by
      rw [hr15]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (696457651847595233 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio15.val * 696457651847595233 < 2 ^ 128
    calc ratio15.val * 696457651847595233 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio16 hratio16
  have hr16 : ratio16.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233)] (2 ^ 64) := by
    rw [hratio16, hr15]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297)] ++ [(16, 696457651847595233)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 16 <;> simp [hb, UScalar.ofNatCore_val_eq]


  apply neg_step htick ha31 (k := 17) (mask := 131072#i32) (C' := 26294789957452057#u128) (by decide) (by omega)
  · have hle : ratio16.val ≤ 2 ^ 64 := by
      rw [hr16]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233)])
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (26294789957452057 : Nat) < 2 ^ 64 := by decide
    simp only [UScalar.ofNatCore_val_eq]
    show ratio16.val * 26294789957452057 < 2 ^ 128
    calc ratio16.val * 26294789957452057 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio17 hratio17
  have hr17 : ratio17.val =
      runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] (2 ^ 64) := by
    rw [hratio17, hr16]
    rw [show [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233)] ++ [(17, 26294789957452057)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 17 <;> simp [hb, UScalar.ofNatCore_val_eq]


  have hle : ratio17.val ≤ 2 ^ 64 := by
    rw [hr17]
    exact runStep_le_self_neg (S := 2 ^ 64) (t := a)
      (cs := [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)])
      (by positivity) (by decide) (2 ^ 64)
  have hbound : ratio17.val * 37481735321082 < 2 ^ 128 := by
    calc ratio17.val * 37481735321082 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by decide)
      _ < 2 ^ 128 := by decide
  step
  have hi : i18 = abs_tick &&& 262144#i32 := IScalar.eq_of_val_eq i18_post
  have hcond : (i18 != 0#i32) = a.testBit 18 := by
    rw [hi]
    exact bit_test abs_tick a 18 htick ha31 262144#i32 (by decide) (by omega)
  by_cases hb : a.testBit 18 <;> first
    | simp only [hcond, hb, Bool.false_eq_true, if_true, if_false]
    | skip
  have _sp0 := @lo_u128_spec
  have _sp1 := @hi_u128_spec
  have _sp2 := @lo_spec
  have _sp3 := @hi_spec
  have _sp4 := @hi_lo_spec
  have _sp5 := @new_spec
  have _sp6 := @copy_spec
  have _sp7 := @mul_u256_spec
  have _sp8 := @shift_word_right_spec
  have _sp9 := @abs_spec
  have _sp10 := @rev_range_next_spec
  have _sp11 := @shift_right_loop0_spec
  · step*
    all_goals first
      | (rw [z_post, Nat.shiftRight_eq_div_pow, i19_post, hr17]
         show runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] (2 ^ 64) * 37481735321082 / 2 ^ 64 =
           runStep (2 ^ 64) a negPairs (2 ^ 64)
         rw [show negPairs = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] ++ [(18, 37481735321082)] from rfl, runStep_snoc]
         simp only [hb, if_true])
      | omega
      | skip
  · simp only [bind_ok, WP.spec_ok]
    rw [hr17]
    show runStep (2 ^ 64) a [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] (2 ^ 64) =
      runStep (2 ^ 64) a negPairs (2 ^ 64)
    rw [show negPairs = [(0, 18445821805675392311), (1, 18444899583751176498), (2, 18443055278223354162), (3, 18439367220385604838), (4, 18431993317065449817), (5, 18417254355718160513), (6, 18387811781193591352), (7, 18329067761203520168), (8, 18212142134806087854), (9, 17980523815641551639), (10, 17526086738831147013), (11, 16651378430235024244), (12, 15030750278693429944), (13, 12247334978882834399), (14, 8131365268884726200), (15, 3584323654723342297), (16, 696457651847595233), (17, 26294789957452057)] ++ [(18, 37481735321082)] from rfl, runStep_snoc]
    simp only [hb, Bool.false_eq_true, if_false]

-- Final assembly for b-031, inside namespace B031 after Steps.lean.

theorem sqrt_spec (t : Std.I32) (hlo : -443636 ≤ t.val)
    (hhi : t.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index t ⦃ p =>
      p.val = if 0 ≤ t.val then
        runStep (2 ^ 96) t.val.toNat posPairs (2 ^ 96) / 2 ^ 32
      else
        runStep (2 ^ 64) (-t.val).toNat negPairs (2 ^ 64) ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  by_cases h : 0 ≤ t.val
  · simp only [h, if_true]
    rw [if_pos (by simp [h])]
    exact pos_spec t h hhi
  · simp only [h, if_false]
    rw [if_neg (by simp [h])]
    exact neg_spec t hlo (by omega)
end B031

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  obtain ⟨p, hp, hpv⟩ := B031.spec_ok_exists
    (B031.sqrt_spec t hlo (by omega))
  obtain ⟨p', hp', hp'v⟩ := B031.spec_ok_exists
    (B031.sqrt_spec t' (by omega) hhi)
  refine ⟨p, p', hp, hp', ?_⟩
  by_cases h : 0 ≤ t.val <;> by_cases h' : 0 ≤ t'.val
  · rw [hpv, hp'v]
    simp only [h, h', if_true]
    exact B031.pos_final_strict (by omega) (by omega)
  · omega
  · rw [hpv, hp'v]
    simp only [h, h', if_false, if_true]
    have ha1 : 1 ≤ (-t.val).toNat := by omega
    have ha : (-t.val).toNat ≤ 443636 := by omega
    have hneg := B031.negRatio_lt_of_pos ha1 ha
    have hpos := B031.posRatio_ge (t := t'.val.toNat) (by omega)
    have hdiv : 2 ^ 64 ≤
        B031.runStep (2 ^ 96) t'.val.toNat B031.posPairs (2 ^ 96) / 2 ^ 32 := by
      rw [Nat.le_div_iff_mul_le (by positivity : (0:Nat) < 2 ^ 32)]
      calc 2 ^ 64 * 2 ^ 32 = 2 ^ 96 := by ring
      _ ≤ B031.runStep (2 ^ 96) t'.val.toNat B031.posPairs (2 ^ 96) := hpos
    omega
  · rw [hpv, hp'v]
    simp only [h, h', if_false]
    exact B031.negRatio_strict (s := (-t'.val).toNat) (t := (-t.val).toNat)
      (by omega) (by omega)

