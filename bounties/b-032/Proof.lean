import OrcaWhirlpoolMath
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math
set_option maxHeartbeats 0
set_option maxRecDepth 10000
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
def runStep (S t : Nat) : List (Nat × Nat) → Nat → Nat
  | [], x => x
  | (b, c) :: rest, x =>
      runStep S t rest (if t.testBit b then x * c / S else x)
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
    exact pos_successor_of_carry (lower := []) (higher := (posPairs.drop 1)) (k := 0) (c := 79232123823359799118286999567) rfl (by decide) (by decide) (by decide) (by intro j hj; omega) h0 (by decide)
  | true =>
    cases h1 : t.testBit 1 with
    | false =>
      exact pos_successor_of_carry (lower := (posPairs.take 1)) (higher := (posPairs.drop 2)) (k := 1) (c := 79236085330515764027303304731) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 := (by omega); rcases hdisj with rfl <;> assumption) h1 (by decide)
    | true =>
      cases h2 : t.testBit 2 with
      | false =>
        exact pos_successor_of_carry (lower := (posPairs.take 2)) (higher := (posPairs.drop 3)) (k := 2) (c := 79244008939048815603706035061) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 := (by omega); rcases hdisj with rfl | rfl <;> assumption) h2 (by decide)
      | true =>
        cases h3 : t.testBit 3 with
        | false =>
          exact pos_successor_of_carry (lower := (posPairs.take 3)) (higher := (posPairs.drop 4)) (k := 3) (c := 79259858533276714757314932305) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases hdisj with rfl | rfl|rfl <;> assumption) h3 (by decide)
        | true =>
          cases h4 : t.testBit 4 with
          | false =>
            exact pos_successor_of_carry (lower := (posPairs.take 4)) (higher := (posPairs.drop 5)) (k := 4) (c := 79291567232598584799939703904) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl <;> assumption) h4 (by decide)
          | true =>
            cases h5 : t.testBit 5 with
            | false =>
              exact pos_successor_of_carry (lower := (posPairs.take 5)) (higher := (posPairs.drop 6)) (k := 5) (c := 79355022692464371645785046466) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl <;> assumption) h5 (by decide)
            | true =>
              cases h6 : t.testBit 6 with
              | false =>
                exact pos_successor_of_carry (lower := (posPairs.take 6)) (higher := (posPairs.drop 7)) (k := 6) (c := 79482085999252804386437311141) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h6 (by decide)
              | true =>
                cases h7 : t.testBit 7 with
                | false =>
                  exact pos_successor_of_carry (lower := (posPairs.take 7)) (higher := (posPairs.drop 8)) (k := 7) (c := 79736823300114093921829183326) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h7 (by decide)
                | true =>
                  cases h8 : t.testBit 8 with
                  | false =>
                    exact pos_successor_of_carry (lower := (posPairs.take 8)) (higher := (posPairs.drop 9)) (k := 8) (c := 80248749790819932309965073892) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h8 (by decide)
                  | true =>
                    cases h9 : t.testBit 9 with
                    | false =>
                      exact pos_successor_of_carry (lower := (posPairs.take 9)) (higher := (posPairs.drop 10)) (k := 9) (c := 81282483887344747381513967011) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h9 (by decide)
                    | true =>
                      cases h10 : t.testBit 10 with
                      | false =>
                        exact pos_successor_of_carry (lower := (posPairs.take 10)) (higher := (posPairs.drop 11)) (k := 10) (c := 83390072131320151908154831281) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h10 (by decide)
                      | true =>
                        cases h11 : t.testBit 11 with
                        | false =>
                          exact pos_successor_of_carry (lower := (posPairs.take 11)) (higher := (posPairs.drop 12)) (k := 11) (c := 87770609709833776024991924138) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h11 (by decide)
                        | true =>
                          cases h12 : t.testBit 12 with
                          | false =>
                            exact pos_successor_of_carry (lower := (posPairs.take 12)) (higher := (posPairs.drop 13)) (k := 12) (c := 97234110755111693312479820773) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h12 (by decide)
                          | true =>
                            cases h13 : t.testBit 13 with
                            | false =>
                              exact pos_successor_of_carry (lower := (posPairs.take 13)) (higher := (posPairs.drop 14)) (k := 13) (c := 119332217159966728226237229890) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h13 (by decide)
                            | true =>
                              cases h14 : t.testBit 14 with
                              | false =>
                                exact pos_successor_of_carry (lower := (posPairs.take 14)) (higher := (posPairs.drop 15)) (k := 14) (c := 179736315981702064433883588727) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h14 (by decide)
                              | true =>
                                cases h15 : t.testBit 15 with
                                | false =>
                                  exact pos_successor_of_carry (lower := (posPairs.take 15)) (higher := (posPairs.drop 16)) (k := 15) (c := 407748233172238350107850275304) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h15 (by decide)
                                | true =>
                                  cases h16 : t.testBit 16 with
                                  | false =>
                                    exact pos_successor_of_carry (lower := (posPairs.take 16)) (higher := (posPairs.drop 17)) (k := 16) (c := 2098478828474011932436660412517) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h16 (by decide)
                                  | true =>
                                    cases h17 : t.testBit 17 with
                                    | false =>
                                      exact pos_successor_of_carry (lower := (posPairs.take 17)) (higher := (posPairs.drop 18)) (k := 17) (c := 55581415166113811149459800483533) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl <;> assumption) h17 (by decide)
                                    | true =>
                                      cases h18 : t.testBit 18 with
                                      | false =>
                                        exact pos_successor_of_carry (lower := (posPairs.take 18)) (higher := []) (k := 18) (c := 38992368544603139932233054999993551) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := (by omega); rcases hdisj with rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl|rfl | rfl <;> assumption) h18 (by decide)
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
theorem posRatio_mono {s t : Nat} (hs : s ≤ t) (ht : t ≤ 443636) :
    runStep (2 ^ 96) s posPairs (2 ^ 96) ≤ runStep (2 ^ 96) t posPairs (2 ^ 96) :=
  le_of_successor (F := fun u => runStep (2 ^ 96) u posPairs (2 ^ 96)) (fun u hu => by have := pos_successor (t := u) hu; omega) hs ht
theorem posRatio_lt {t : Nat} (ht : t ≤ 443636) :
    runStep (2 ^ 96) t posPairs (2 ^ 96) < 2 ^ 128 := by
  have hmono := posRatio_mono ht (Nat.le_refl 443636)
  have hmax : runStep (2 ^ 96) 443636 posPairs (2 ^ 96) < 2 ^ 128 := by decide
  omega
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
  have _st_lo_u128_spec := @lo_u128_spec
  step*
  simp_all [B, Nat.shiftRight_eq_div_pow]
theorem lo_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x
      ⦃ r => r.val = x.val % B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
    math.u256_math.U64_MAX
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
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
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      have _st_copy_spec := @copy_spec
      have _st_mul_u256_spec := @mul_u256_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  step*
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
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      have _st_copy_spec := @copy_spec
      have _st_mul_u256_spec := @mul_u256_spec
      have _st_shift_word_right_spec := @shift_word_right_spec
      have _st_abs_spec := @abs_spec
      have _st_rev_range_next_spec := @rev_range_next_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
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
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      have _st_copy_spec := @copy_spec
      have _st_mul_u256_spec := @mul_u256_spec
      have _st_shift_word_right_spec := @shift_word_right_spec
      have _st_abs_spec := @abs_spec
      have _st_rev_range_next_spec := @rev_range_next_spec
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
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_copy_spec := @copy_spec
    have _st_mul_u256_spec := @mul_u256_spec
    have _st_shift_word_right_spec := @shift_word_right_spec
    have _st_abs_spec := @abs_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    step*
    all_goals
      rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp_all <;> omega
  · exact Or.inl ⟨rfl, rfl⟩
theorem shift_right_96_spec (x : U256) :
    math.u256_math.U256Muldiv.shift_right x 96#u32 ⦃ z =>
      V z = V x / 2 ^ 96 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
    math.u256_math.U64_RESOLUTION math.u256_math.NUM_WORDS
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  step*
  apply WP.spec_bind
    (shift_right_loop1_spec result1 i2 (by omega) shift_amount1
      shift_amount1_post)
  rintro result2 ⟨hr0, hr1, hr2, hr3⟩
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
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
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  step*
  have hi : i = tick &&& mask := IScalar.eq_of_val_eq i_post
  have hcond : (i != 0#i32) = a.testBit k := by
    rw [hi]
    exact bit_test tick a k htick ha mask hmask hk
  by_cases hb : a.testBit k <;> simp only [hcond, hb,
    Bool.false_eq_true, if_true, if_false]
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
  have hr0 : ratio.val = runStep (2 ^ 96) a (posPairs.take 1) (2 ^ 96) := by
    rw [hratio]
    by_cases hb : a.testBit 0 <;> simp [runStep, hb, posPairs]
  apply pos_step htick ha31 (k := 1) (mask := 2#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio.val * 79236085330515764027303304731 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 1) ++ [(1, 79236085330515764027303304731)]) (2 ^ 96) := by
      rw [hr0, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 2)
          (runStep (2 ^ 96) a ((posPairs.take 1) ++ [(1, 79236085330515764027303304731)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 1) ++ [(1, 79236085330515764027303304731)]) ++ (posPairs.drop 2) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 2))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 1) ++ [(1, 79236085330515764027303304731)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio1 hratio1
  have hr1 : ratio1.val =
      runStep (2 ^ 96) a (posPairs.take 2) (2 ^ 96) := by
    rw [hratio1, hr0]
    rw [show (posPairs.take 2) = (posPairs.take 1) ++ [(1, 79236085330515764027303304731)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 1 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 2) (mask := 4#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio1.val * 79244008939048815603706035061 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 2) ++ [(2, 79244008939048815603706035061)]) (2 ^ 96) := by
      rw [hr1, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 3)
          (runStep (2 ^ 96) a ((posPairs.take 2) ++ [(2, 79244008939048815603706035061)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 2) ++ [(2, 79244008939048815603706035061)]) ++ (posPairs.drop 3) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 3))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 2) ++ [(2, 79244008939048815603706035061)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio2 hratio2
  have hr2 : ratio2.val =
      runStep (2 ^ 96) a (posPairs.take 3) (2 ^ 96) := by
    rw [hratio2, hr1]
    rw [show (posPairs.take 3) = (posPairs.take 2) ++ [(2, 79244008939048815603706035061)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 2 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 3) (mask := 8#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio2.val * 79259858533276714757314932305 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 3) ++ [(3, 79259858533276714757314932305)]) (2 ^ 96) := by
      rw [hr2, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 4)
          (runStep (2 ^ 96) a ((posPairs.take 3) ++ [(3, 79259858533276714757314932305)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 3) ++ [(3, 79259858533276714757314932305)]) ++ (posPairs.drop 4) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 4))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 3) ++ [(3, 79259858533276714757314932305)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio3 hratio3
  have hr3 : ratio3.val =
      runStep (2 ^ 96) a (posPairs.take 4) (2 ^ 96) := by
    rw [hratio3, hr2]
    rw [show (posPairs.take 4) = (posPairs.take 3) ++ [(3, 79259858533276714757314932305)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 3 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 4) (mask := 16#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio3.val * 79291567232598584799939703904 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 4) ++ [(4, 79291567232598584799939703904)]) (2 ^ 96) := by
      rw [hr3, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 5)
          (runStep (2 ^ 96) a ((posPairs.take 4) ++ [(4, 79291567232598584799939703904)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 4) ++ [(4, 79291567232598584799939703904)]) ++ (posPairs.drop 5) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 5))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 4) ++ [(4, 79291567232598584799939703904)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio4 hratio4
  have hr4 : ratio4.val =
      runStep (2 ^ 96) a (posPairs.take 5) (2 ^ 96) := by
    rw [hratio4, hr3]
    rw [show (posPairs.take 5) = (posPairs.take 4) ++ [(4, 79291567232598584799939703904)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 4 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 5) (mask := 32#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio4.val * 79355022692464371645785046466 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 5) ++ [(5, 79355022692464371645785046466)]) (2 ^ 96) := by
      rw [hr4, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 6)
          (runStep (2 ^ 96) a ((posPairs.take 5) ++ [(5, 79355022692464371645785046466)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 5) ++ [(5, 79355022692464371645785046466)]) ++ (posPairs.drop 6) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 6))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 5) ++ [(5, 79355022692464371645785046466)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio5 hratio5
  have hr5 : ratio5.val =
      runStep (2 ^ 96) a (posPairs.take 6) (2 ^ 96) := by
    rw [hratio5, hr4]
    rw [show (posPairs.take 6) = (posPairs.take 5) ++ [(5, 79355022692464371645785046466)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 5 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 6) (mask := 64#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio5.val * 79482085999252804386437311141 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 6) ++ [(6, 79482085999252804386437311141)]) (2 ^ 96) := by
      rw [hr5, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 7)
          (runStep (2 ^ 96) a ((posPairs.take 6) ++ [(6, 79482085999252804386437311141)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 6) ++ [(6, 79482085999252804386437311141)]) ++ (posPairs.drop 7) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 7))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 6) ++ [(6, 79482085999252804386437311141)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio6 hratio6
  have hr6 : ratio6.val =
      runStep (2 ^ 96) a (posPairs.take 7) (2 ^ 96) := by
    rw [hratio6, hr5]
    rw [show (posPairs.take 7) = (posPairs.take 6) ++ [(6, 79482085999252804386437311141)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 6 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 7) (mask := 128#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio6.val * 79736823300114093921829183326 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 7) ++ [(7, 79736823300114093921829183326)]) (2 ^ 96) := by
      rw [hr6, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 8)
          (runStep (2 ^ 96) a ((posPairs.take 7) ++ [(7, 79736823300114093921829183326)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 7) ++ [(7, 79736823300114093921829183326)]) ++ (posPairs.drop 8) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 8))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 7) ++ [(7, 79736823300114093921829183326)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio7 hratio7
  have hr7 : ratio7.val =
      runStep (2 ^ 96) a (posPairs.take 8) (2 ^ 96) := by
    rw [hratio7, hr6]
    rw [show (posPairs.take 8) = (posPairs.take 7) ++ [(7, 79736823300114093921829183326)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 7 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 8) (mask := 256#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio7.val * 80248749790819932309965073892 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 8) ++ [(8, 80248749790819932309965073892)]) (2 ^ 96) := by
      rw [hr7, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 9)
          (runStep (2 ^ 96) a ((posPairs.take 8) ++ [(8, 80248749790819932309965073892)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 8) ++ [(8, 80248749790819932309965073892)]) ++ (posPairs.drop 9) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 9))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 8) ++ [(8, 80248749790819932309965073892)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio8 hratio8
  have hr8 : ratio8.val =
      runStep (2 ^ 96) a (posPairs.take 9) (2 ^ 96) := by
    rw [hratio8, hr7]
    rw [show (posPairs.take 9) = (posPairs.take 8) ++ [(8, 80248749790819932309965073892)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 8 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 9) (mask := 512#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio8.val * 81282483887344747381513967011 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 9) ++ [(9, 81282483887344747381513967011)]) (2 ^ 96) := by
      rw [hr8, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 10)
          (runStep (2 ^ 96) a ((posPairs.take 9) ++ [(9, 81282483887344747381513967011)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 9) ++ [(9, 81282483887344747381513967011)]) ++ (posPairs.drop 10) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 10))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 9) ++ [(9, 81282483887344747381513967011)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio9 hratio9
  have hr9 : ratio9.val =
      runStep (2 ^ 96) a (posPairs.take 10) (2 ^ 96) := by
    rw [hratio9, hr8]
    rw [show (posPairs.take 10) = (posPairs.take 9) ++ [(9, 81282483887344747381513967011)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 9 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 10) (mask := 1024#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio9.val * 83390072131320151908154831281 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 10) ++ [(10, 83390072131320151908154831281)]) (2 ^ 96) := by
      rw [hr9, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 11)
          (runStep (2 ^ 96) a ((posPairs.take 10) ++ [(10, 83390072131320151908154831281)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 10) ++ [(10, 83390072131320151908154831281)]) ++ (posPairs.drop 11) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 11))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 10) ++ [(10, 83390072131320151908154831281)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio10 hratio10
  have hr10 : ratio10.val =
      runStep (2 ^ 96) a (posPairs.take 11) (2 ^ 96) := by
    rw [hratio10, hr9]
    rw [show (posPairs.take 11) = (posPairs.take 10) ++ [(10, 83390072131320151908154831281)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 10 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 11) (mask := 2048#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio10.val * 87770609709833776024991924138 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 11) ++ [(11, 87770609709833776024991924138)]) (2 ^ 96) := by
      rw [hr10, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 12)
          (runStep (2 ^ 96) a ((posPairs.take 11) ++ [(11, 87770609709833776024991924138)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 11) ++ [(11, 87770609709833776024991924138)]) ++ (posPairs.drop 12) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 12))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 11) ++ [(11, 87770609709833776024991924138)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio11 hratio11
  have hr11 : ratio11.val =
      runStep (2 ^ 96) a (posPairs.take 12) (2 ^ 96) := by
    rw [hratio11, hr10]
    rw [show (posPairs.take 12) = (posPairs.take 11) ++ [(11, 87770609709833776024991924138)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 11 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 12) (mask := 4096#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio11.val * 97234110755111693312479820773 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 12) ++ [(12, 97234110755111693312479820773)]) (2 ^ 96) := by
      rw [hr11, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 13)
          (runStep (2 ^ 96) a ((posPairs.take 12) ++ [(12, 97234110755111693312479820773)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 12) ++ [(12, 97234110755111693312479820773)]) ++ (posPairs.drop 13) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 13))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 12) ++ [(12, 97234110755111693312479820773)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio12 hratio12
  have hr12 : ratio12.val =
      runStep (2 ^ 96) a (posPairs.take 13) (2 ^ 96) := by
    rw [hratio12, hr11]
    rw [show (posPairs.take 13) = (posPairs.take 12) ++ [(12, 97234110755111693312479820773)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 12 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 13) (mask := 8192#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio12.val * 119332217159966728226237229890 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 13) ++ [(13, 119332217159966728226237229890)]) (2 ^ 96) := by
      rw [hr12, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 14)
          (runStep (2 ^ 96) a ((posPairs.take 13) ++ [(13, 119332217159966728226237229890)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 13) ++ [(13, 119332217159966728226237229890)]) ++ (posPairs.drop 14) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 14))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 13) ++ [(13, 119332217159966728226237229890)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio13 hratio13
  have hr13 : ratio13.val =
      runStep (2 ^ 96) a (posPairs.take 14) (2 ^ 96) := by
    rw [hratio13, hr12]
    rw [show (posPairs.take 14) = (posPairs.take 13) ++ [(13, 119332217159966728226237229890)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 13 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 14) (mask := 16384#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio13.val * 179736315981702064433883588727 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 14) ++ [(14, 179736315981702064433883588727)]) (2 ^ 96) := by
      rw [hr13, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 15)
          (runStep (2 ^ 96) a ((posPairs.take 14) ++ [(14, 179736315981702064433883588727)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 14) ++ [(14, 179736315981702064433883588727)]) ++ (posPairs.drop 15) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 15))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 14) ++ [(14, 179736315981702064433883588727)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio14 hratio14
  have hr14 : ratio14.val =
      runStep (2 ^ 96) a (posPairs.take 15) (2 ^ 96) := by
    rw [hratio14, hr13]
    rw [show (posPairs.take 15) = (posPairs.take 14) ++ [(14, 179736315981702064433883588727)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 14 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 15) (mask := 32768#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio14.val * 407748233172238350107850275304 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 15) ++ [(15, 407748233172238350107850275304)]) (2 ^ 96) := by
      rw [hr14, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 16)
          (runStep (2 ^ 96) a ((posPairs.take 15) ++ [(15, 407748233172238350107850275304)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 15) ++ [(15, 407748233172238350107850275304)]) ++ (posPairs.drop 16) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 16))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 15) ++ [(15, 407748233172238350107850275304)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio15 hratio15
  have hr15 : ratio15.val =
      runStep (2 ^ 96) a (posPairs.take 16) (2 ^ 96) := by
    rw [hratio15, hr14]
    rw [show (posPairs.take 16) = (posPairs.take 15) ++ [(15, 407748233172238350107850275304)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 15 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 16) (mask := 65536#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio15.val * 2098478828474011932436660412517 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 16) ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96) := by
      rw [hr15, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 17)
          (runStep (2 ^ 96) a ((posPairs.take 16) ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 16) ++ [(16, 2098478828474011932436660412517)]) ++ (posPairs.drop 17) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 17))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 16) ++ [(16, 2098478828474011932436660412517)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio16 hratio16
  have hr16 : ratio16.val =
      runStep (2 ^ 96) a (posPairs.take 17) (2 ^ 96) := by
    rw [hratio16, hr15]
    rw [show (posPairs.take 17) = (posPairs.take 16) ++ [(16, 2098478828474011932436660412517)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 16 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 17) (mask := 131072#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio16.val * 55581415166113811149459800483533 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 17) ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96) := by
      rw [hr16, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a (posPairs.drop 18)
          (runStep (2 ^ 96) a ((posPairs.take 17) ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96)) := by
      conv_lhs => rw [show posPairs = ((posPairs.take 17) ++ [(17, 55581415166113811149459800483533)]) ++ (posPairs.drop 18) from rfl]
      rw [runStep_append]
    have hge := runStep_ge_self_pos (S := 2 ^ 96) (t := a) (cs := (posPairs.drop 18))
      (by positivity) (by decide)
      (runStep (2 ^ 96) a ((posPairs.take 17) ++ [(17, 55581415166113811149459800483533)]) (2 ^ 96))
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio17 hratio17
  have hr17 : ratio17.val =
      runStep (2 ^ 96) a (posPairs.take 18) (2 ^ 96) := by
    rw [hratio17, hr16]
    rw [show (posPairs.take 18) = (posPairs.take 17) ++ [(17, 55581415166113811149459800483533)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 17 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply pos_step htick ha31 (k := 18) (mask := 262144#i32) (by decide) (by omega)
  · intro hb
    simp only [UScalar.ofNatCore_val_eq]
    have hnext : ratio17.val * 38992368544603139932233054999993551 / 2 ^ 96 =
        runStep (2 ^ 96) a ((posPairs.take 18) ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96) := by
      rw [hr17, runStep_snoc, if_pos hb]
    have hfull : runStep (2 ^ 96) a posPairs (2 ^ 96) =
        runStep (2 ^ 96) a ((posPairs.take 18) ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96) := rfl
    have hge : runStep (2 ^ 96) a ((posPairs.take 18) ++ [(18, 38992368544603139932233054999993551)]) (2 ^ 96) ≤
        runStep (2 ^ 96) a posPairs (2 ^ 96) := by rw [hfull]
    have hlt := posRatio_lt (t := a) ha443
    omega
  intro ratio18 hratio18
  have hr18 : ratio18.val =
      runStep (2 ^ 96) a posPairs (2 ^ 96) := by
    rw [hratio18, hr17]
    conv_rhs => rw [show posPairs = (posPairs.take 18) ++ [(18, 38992368544603139932233054999993551)] from rfl]
    rw [runStep_snoc]
    by_cases hb : a.testBit 18 <;> simp [hb, UScalar.ofNatCore_val_eq]
  clear hr0 hr1 hr2 hr3 hr4 hr5 hr6 hr7 hr8 hr9 hr10 hr11 hr12 hr13 hr14
    hr15 hr16 hr17 hratio hratio1 hratio2 hratio3 hratio4 hratio5 hratio6
    hratio7 hratio8 hratio9 hratio10 hratio11 hratio12 hratio13 hratio14
    hratio15 hratio16 hratio17 hratio18
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_copy_spec := @copy_spec
  have _st_mul_u256_spec := @mul_u256_spec
  have _st_shift_word_right_spec := @shift_word_right_spec
  have _st_abs_spec := @abs_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  step*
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
  have hr0 : ratio.val = runStep (2 ^ 64) a (negPairs.take 1) (2 ^ 64) := by
    rw [hratio]
    by_cases hb : a.testBit 0 <;> simp [runStep, hb, negPairs]
  apply neg_step htick ha31 (k := 1) (mask := 2#i32) (C' := 18444899583751176498#u128) (by decide) (by omega)
  · have hle : ratio.val ≤ 2 ^ 64 := by
      rw [hr0]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 1))
        (by positivity) (by decide) (2 ^ 64)
      exact h
    have hC : (18444899583751176498 : Nat) < 2 ^ 64 := by decide
    show ratio.val * 18444899583751176498 < 2 ^ 128
    calc ratio.val * 18444899583751176498 ≤ 2 ^ 64 * (2 ^ 64 - 1) :=
          Nat.mul_le_mul hle (by omega)
      _ < 2 ^ 128 := by decide
  intro ratio1 hratio1
  have hr1 : ratio1.val =
      runStep (2 ^ 64) a (negPairs.take 2) (2 ^ 64) := by
    rw [hratio1, hr0]
    rw [show (negPairs.take 2) = (negPairs.take 1) ++ [(1, 18444899583751176498)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 1 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 2) (mask := 4#i32) (C' := 18443055278223354162#u128) (by decide) (by omega)
  · have hle : ratio1.val ≤ 2 ^ 64 := by
      rw [hr1]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 2))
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
      runStep (2 ^ 64) a (negPairs.take 3) (2 ^ 64) := by
    rw [hratio2, hr1]
    rw [show (negPairs.take 3) = (negPairs.take 2) ++ [(2, 18443055278223354162)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 2 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 3) (mask := 8#i32) (C' := 18439367220385604838#u128) (by decide) (by omega)
  · have hle : ratio2.val ≤ 2 ^ 64 := by
      rw [hr2]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 3))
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
      runStep (2 ^ 64) a (negPairs.take 4) (2 ^ 64) := by
    rw [hratio3, hr2]
    rw [show (negPairs.take 4) = (negPairs.take 3) ++ [(3, 18439367220385604838)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 3 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 4) (mask := 16#i32) (C' := 18431993317065449817#u128) (by decide) (by omega)
  · have hle : ratio3.val ≤ 2 ^ 64 := by
      rw [hr3]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 4))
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
      runStep (2 ^ 64) a (negPairs.take 5) (2 ^ 64) := by
    rw [hratio4, hr3]
    rw [show (negPairs.take 5) = (negPairs.take 4) ++ [(4, 18431993317065449817)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 4 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 5) (mask := 32#i32) (C' := 18417254355718160513#u128) (by decide) (by omega)
  · have hle : ratio4.val ≤ 2 ^ 64 := by
      rw [hr4]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 5))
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
      runStep (2 ^ 64) a (negPairs.take 6) (2 ^ 64) := by
    rw [hratio5, hr4]
    rw [show (negPairs.take 6) = (negPairs.take 5) ++ [(5, 18417254355718160513)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 5 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 6) (mask := 64#i32) (C' := 18387811781193591352#u128) (by decide) (by omega)
  · have hle : ratio5.val ≤ 2 ^ 64 := by
      rw [hr5]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 6))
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
      runStep (2 ^ 64) a (negPairs.take 7) (2 ^ 64) := by
    rw [hratio6, hr5]
    rw [show (negPairs.take 7) = (negPairs.take 6) ++ [(6, 18387811781193591352)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 6 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 7) (mask := 128#i32) (C' := 18329067761203520168#u128) (by decide) (by omega)
  · have hle : ratio6.val ≤ 2 ^ 64 := by
      rw [hr6]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 7))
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
      runStep (2 ^ 64) a (negPairs.take 8) (2 ^ 64) := by
    rw [hratio7, hr6]
    rw [show (negPairs.take 8) = (negPairs.take 7) ++ [(7, 18329067761203520168)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 7 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 8) (mask := 256#i32) (C' := 18212142134806087854#u128) (by decide) (by omega)
  · have hle : ratio7.val ≤ 2 ^ 64 := by
      rw [hr7]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 8))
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
      runStep (2 ^ 64) a (negPairs.take 9) (2 ^ 64) := by
    rw [hratio8, hr7]
    rw [show (negPairs.take 9) = (negPairs.take 8) ++ [(8, 18212142134806087854)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 8 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 9) (mask := 512#i32) (C' := 17980523815641551639#u128) (by decide) (by omega)
  · have hle : ratio8.val ≤ 2 ^ 64 := by
      rw [hr8]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 9))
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
      runStep (2 ^ 64) a (negPairs.take 10) (2 ^ 64) := by
    rw [hratio9, hr8]
    rw [show (negPairs.take 10) = (negPairs.take 9) ++ [(9, 17980523815641551639)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 9 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 10) (mask := 1024#i32) (C' := 17526086738831147013#u128) (by decide) (by omega)
  · have hle : ratio9.val ≤ 2 ^ 64 := by
      rw [hr9]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 10))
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
      runStep (2 ^ 64) a (negPairs.take 11) (2 ^ 64) := by
    rw [hratio10, hr9]
    rw [show (negPairs.take 11) = (negPairs.take 10) ++ [(10, 17526086738831147013)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 10 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 11) (mask := 2048#i32) (C' := 16651378430235024244#u128) (by decide) (by omega)
  · have hle : ratio10.val ≤ 2 ^ 64 := by
      rw [hr10]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 11))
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
      runStep (2 ^ 64) a (negPairs.take 12) (2 ^ 64) := by
    rw [hratio11, hr10]
    rw [show (negPairs.take 12) = (negPairs.take 11) ++ [(11, 16651378430235024244)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 11 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 12) (mask := 4096#i32) (C' := 15030750278693429944#u128) (by decide) (by omega)
  · have hle : ratio11.val ≤ 2 ^ 64 := by
      rw [hr11]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 12))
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
      runStep (2 ^ 64) a (negPairs.take 13) (2 ^ 64) := by
    rw [hratio12, hr11]
    rw [show (negPairs.take 13) = (negPairs.take 12) ++ [(12, 15030750278693429944)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 12 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 13) (mask := 8192#i32) (C' := 12247334978882834399#u128) (by decide) (by omega)
  · have hle : ratio12.val ≤ 2 ^ 64 := by
      rw [hr12]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 13))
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
      runStep (2 ^ 64) a (negPairs.take 14) (2 ^ 64) := by
    rw [hratio13, hr12]
    rw [show (negPairs.take 14) = (negPairs.take 13) ++ [(13, 12247334978882834399)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 13 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 14) (mask := 16384#i32) (C' := 8131365268884726200#u128) (by decide) (by omega)
  · have hle : ratio13.val ≤ 2 ^ 64 := by
      rw [hr13]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 14))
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
      runStep (2 ^ 64) a (negPairs.take 15) (2 ^ 64) := by
    rw [hratio14, hr13]
    rw [show (negPairs.take 15) = (negPairs.take 14) ++ [(14, 8131365268884726200)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 14 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 15) (mask := 32768#i32) (C' := 3584323654723342297#u128) (by decide) (by omega)
  · have hle : ratio14.val ≤ 2 ^ 64 := by
      rw [hr14]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 15))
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
      runStep (2 ^ 64) a (negPairs.take 16) (2 ^ 64) := by
    rw [hratio15, hr14]
    rw [show (negPairs.take 16) = (negPairs.take 15) ++ [(15, 3584323654723342297)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 15 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 16) (mask := 65536#i32) (C' := 696457651847595233#u128) (by decide) (by omega)
  · have hle : ratio15.val ≤ 2 ^ 64 := by
      rw [hr15]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 16))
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
      runStep (2 ^ 64) a (negPairs.take 17) (2 ^ 64) := by
    rw [hratio16, hr15]
    rw [show (negPairs.take 17) = (negPairs.take 16) ++ [(16, 696457651847595233)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 16 <;> simp [hb, UScalar.ofNatCore_val_eq]
  apply neg_step htick ha31 (k := 17) (mask := 131072#i32) (C' := 26294789957452057#u128) (by decide) (by omega)
  · have hle : ratio16.val ≤ 2 ^ 64 := by
      rw [hr16]
      have h := runStep_le_self_neg (S := 2 ^ 64) (t := a) (cs := (negPairs.take 17))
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
      runStep (2 ^ 64) a (negPairs.take 18) (2 ^ 64) := by
    rw [hratio17, hr16]
    rw [show (negPairs.take 18) = (negPairs.take 17) ++ [(17, 26294789957452057)] from rfl, runStep_snoc]
    by_cases hb : a.testBit 17 <;> simp [hb, UScalar.ofNatCore_val_eq]
  have hle : ratio17.val ≤ 2 ^ 64 := by
    rw [hr17]
    exact runStep_le_self_neg (S := 2 ^ 64) (t := a)
      (cs := (negPairs.take 18))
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
  · step*
    all_goals first
      | (rw [z_post, Nat.shiftRight_eq_div_pow, i19_post, hr17]
         show runStep (2 ^ 64) a (negPairs.take 18) (2 ^ 64) * 37481735321082 / 2 ^ 64 =
           runStep (2 ^ 64) a negPairs (2 ^ 64)
         conv_rhs => rw [show negPairs = (negPairs.take 18) ++ [(18, 37481735321082)] from rfl]
         rw [runStep_snoc]
         simp only [hb, if_true])
      | omega
      | skip
  · simp only [bind_ok, WP.spec_ok]
    rw [hr17]
    show runStep (2 ^ 64) a (negPairs.take 18) (2 ^ 64) =
      runStep (2 ^ 64) a negPairs (2 ^ 64)
    conv_rhs => rw [show negPairs = (negPairs.take 18) ++ [(18, 37481735321082)] from rfl]
    rw [runStep_snoc]
    simp only [hb, Bool.false_eq_true, if_false]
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
namespace B032
noncomputable def beta : ℝ := Real.logb 2 (10001 / 10000) / 2
theorem log_two_bounds : 6931471803 / 10000000000 < Real.log 2 ∧
    Real.log 2 < 6931471808 / 10000000000 := by
  have hnear : |Real.log 2 - 287209 / 414355| ≤ 1 / 10 ^ 10 := by
    suffices h : |Real.log 2 - 287209 / 414355| ≤
        1 / 17179869184 + (1 / 10 ^ 10 - 1 / 2 ^ 34) by
      norm_num1 at h ⊢
      exact h
    have ht : |(2⁻¹ : ℝ)| = 2⁻¹ := by rw [abs_of_pos]; simp
    have hz := Real.abs_log_sub_add_sum_range_le
      (show |(2⁻¹ : ℝ)| < 1 by rw [ht]; norm_num) 34
    rw [ht] at hz
    norm_num1 at hz
    rw [one_div (2 : ℝ), Real.log_inv, ← sub_eq_add_neg, abs_sub_comm] at hz
    exact le_trans (abs_sub_le _ _ _) (add_le_add hz (by norm_num))
  constructor <;> linarith [abs_le.mp hnear]
theorem log_one_add_bounds :
    99995000333 / 1000000000000000 < Real.log (10001 / 10000) ∧
    Real.log (10001 / 10000) < 99995000334 / 1000000000000000 := by
  have hz := Real.abs_log_sub_add_sum_range_le
    (x := (-1 / 10000 : ℝ)) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at hz
  constructor <;> linarith [abs_le.mp hz]
theorem beta_bounds : 721311455 / 10000000000000 ≤ beta ∧
    beta ≤ 721311456 / 10000000000000 := by
  have h2 := log_two_bounds
  have h1 := log_one_add_bounds
  have hbeta : beta = Real.log (10001 / 10000) / (2 * Real.log 2) := by
    simp [beta, Real.logb]
    ring
  rw [hbeta]
  constructor
  · rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    linarith [h1.1, h2.2]
  · rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * Real.log 2)]
    linarith [h1.2, h2.1]
theorem beta_pos : 0 < beta := by
  have h := beta_bounds.1
  norm_num at h ⊢
  linarith
theorem mul_beta_close :
    |(59543866431248 / 4294967296 : ℝ) * beta - 1| ≤ 1 / 1000000000 := by
  have h := beta_bounds
  rw [abs_le]
  constructor <;> linarith [h.1, h.2]
theorem logb_ratio_bound {a b d : ℝ} (ha : 0 < a) (hb : 0 < b) (hd : 0 ≤ d)
    (h1 : a ≤ b * (1 + d)) (h2 : b ≤ a * (1 + d)) :
    |Real.logb 2 a - Real.logb 2 b| ≤ 3 / 2 * d := by
  have hlog2 : (0 : ℝ) < Real.log 2 := by
    have h := log_two_bounds.1
    norm_num at h
    linarith
  have key : ∀ x y : ℝ, 0 < x → 0 < y → x ≤ y * (1 + d) →
      Real.logb 2 x - Real.logb 2 y ≤ 3 / 2 * d := by
    intro x y hx hy hxy
    have hdiv : x / y ≤ 1 + d := by
      rw [div_le_iff₀ hy]
      linarith [hxy]
    have hlog : Real.log (x / y) ≤ d := by
      have h := Real.log_le_sub_one_of_pos (show 0 < x / y by positivity)
      linarith [hdiv]
    have heq : Real.logb 2 x - Real.logb 2 y = Real.log (x / y) / Real.log 2 := by
      simp [Real.logb, Real.log_div hx.ne' hy.ne']
      ring
    rw [heq]
    rw [div_le_iff₀ hlog2]
    have h2b := log_two_bounds.1
    nlinarith [hlog, hd, h2b]
  rw [abs_le]
  constructor
  · have h := key b a hb ha h2
    linarith
  · exact key a b ha hb h1
def posC : Nat → Nat
  | 0 => 79232123823359799118286999567
  | 1 => 79236085330515764027303304731
  | 2 => 79244008939048815603706035061
  | 3 => 79259858533276714757314932305
  | 4 => 79291567232598584799939703904
  | 5 => 79355022692464371645785046466
  | 6 => 79482085999252804386437311141
  | 7 => 79736823300114093921829183326
  | 8 => 80248749790819932309965073892
  | 9 => 81282483887344747381513967011
  | 10 => 83390072131320151908154831281
  | 11 => 87770609709833776024991924138
  | 12 => 97234110755111693312479820773
  | 13 => 119332217159966728226237229890
  | 14 => 179736315981702064433883588727
  | 15 => 407748233172238350107850275304
  | 16 => 2098478828474011932436660412517
  | 17 => 55581415166113811149459800483533
  | 18 => 38992368544603139932233054999993551
  | _ => 38992368544603139932233054999993551
def negC : Nat → Nat
  | 0 => 18445821805675392311
  | 1 => 18444899583751176498
  | 2 => 18443055278223354162
  | 3 => 18439367220385604838
  | 4 => 18431993317065449817
  | 5 => 18417254355718160513
  | 6 => 18387811781193591352
  | 7 => 18329067761203520168
  | 8 => 18212142134806087854
  | 9 => 17980523815641551639
  | 10 => 17526086738831147013
  | 11 => 16651378430235024244
  | 12 => 15030750278693429944
  | 13 => 12247334978882834399
  | 14 => 8131365268884726200
  | 15 => 3584323654723342297
  | 16 => 696457651847595233
  | 17 => 26294789957452057
  | 18 => 37481735321082
  | _ => 37481735321082
theorem posC_pos {k : Nat} (hk : k ≤ 18) : 0 < posC k := by
  have h : ∀ k < 19, 0 < posC k := by decide
  exact h k (by omega)
theorem negC_pos {k : Nat} (hk : k ≤ 18) : 0 < negC k := by
  have h : ∀ k < 19, 0 < negC k := by decide
  exact h k (by omega)
theorem posC_step_nat {k : Nat} (hk : k < 18) :
    posC (k + 1) * 2 ^ 96 * 10 ^ 14 ≤ posC k ^ 2 * (10 ^ 14 + 1) ∧
    posC k ^ 2 * 10 ^ 14 ≤ posC (k + 1) * 2 ^ 96 * (10 ^ 14 + 1) := by
  have h : ∀ k < 18,
      posC (k + 1) * 2 ^ 96 * 10 ^ 14 ≤ posC k ^ 2 * (10 ^ 14 + 1) ∧
      posC k ^ 2 * 10 ^ 14 ≤ posC (k + 1) * 2 ^ 96 * (10 ^ 14 + 1) := by
    decide
  exact h k hk
theorem negC_step_nat {k : Nat} (hk : k < 18) :
    negC (k + 1) * 2 ^ 64 * 10 ^ 14 ≤ negC k ^ 2 * (10 ^ 14 + 1) ∧
    negC k ^ 2 * 10 ^ 14 ≤ negC (k + 1) * 2 ^ 64 * (10 ^ 14 + 1) := by
  have h : ∀ k < 18,
      negC (k + 1) * 2 ^ 64 * 10 ^ 14 ≤ negC k ^ 2 * (10 ^ 14 + 1) ∧
      negC k ^ 2 * 10 ^ 14 ≤ negC (k + 1) * 2 ^ 64 * (10 ^ 14 + 1) := by
    decide
  exact h k hk
theorem posC_base_nat :
    posC 0 ^ 2 * 10000 * 10 ^ 13 ≤ 10001 * 2 ^ 192 * (10 ^ 13 + 1) ∧
    10001 * 2 ^ 192 * 10 ^ 13 ≤ posC 0 ^ 2 * 10000 * (10 ^ 13 + 1) := by
  decide
theorem negC_base_nat :
    negC 0 ^ 2 * 10001 * 10 ^ 13 ≤ 10000 * 2 ^ 128 * (10 ^ 13 + 1) ∧
    10000 * 2 ^ 128 * 10 ^ 13 ≤ negC 0 ^ 2 * 10001 * (10 ^ 13 + 1) := by
  decide
theorem div_ratio_le {c1 c0 s : ℝ} (hs : 0 < s)
    (h : c1 * s * 10 ^ 14 ≤ c0 ^ 2 * (10 ^ 14 + 1)) :
    c1 / s ≤ (c0 / s) ^ 2 * (1 + 1 / 10 ^ 14) := by
  rw [div_le_iff₀ hs]
  have heq : (c0 / s) ^ 2 * (1 + 1 / 10 ^ 14) * s =
      c0 ^ 2 * (10 ^ 14 + 1) / (s * 10 ^ 14) := by
    field_simp
  rw [heq, le_div_iff₀ (by positivity)]
  nlinarith [h, hs]
theorem div_ratio_ge {c1 c0 s : ℝ} (hs : 0 < s)
    (h : c0 ^ 2 * 10 ^ 14 ≤ c1 * s * (10 ^ 14 + 1)) :
    (c0 / s) ^ 2 ≤ (c1 / s) * (1 + 1 / 10 ^ 14) := by
  rw [div_pow, div_le_iff₀ (by positivity : (0 : ℝ) < s ^ 2)]
  have heq : c1 / s * (1 + 1 / 10 ^ 14) * s ^ 2 =
      c1 * s * (10 ^ 14 + 1) / 10 ^ 14 := by
    field_simp
  rw [heq, le_div_iff₀ (by norm_num : (0 : ℝ) < 10 ^ 14)]
  nlinarith [h]
theorem posC_log_step {k : Nat} (hk : k < 18) :
    |Real.logb 2 (posC (k + 1) / 2 ^ 96) -
      2 * Real.logb 2 ((posC k : ℝ) / 2 ^ 96)| ≤ 3 / 2 / 10 ^ 14 := by
  have hnat := posC_step_nat hk
  have h1 : (posC (k + 1) : ℝ) * 2 ^ 96 * 10 ^ 14 ≤
      (posC k : ℝ) ^ 2 * (10 ^ 14 + 1) := by
    exact_mod_cast hnat.1
  have h2 : (posC k : ℝ) ^ 2 * 10 ^ 14 ≤
      (posC (k + 1) : ℝ) * 2 ^ 96 * (10 ^ 14 + 1) := by
    exact_mod_cast hnat.2
  have hpos1 : (0 : ℝ) < (posC (k + 1) : ℝ) / 2 ^ 96 := by
    apply div_pos _ (by positivity)
    exact_mod_cast posC_pos (by omega)
  have hpos2 : (0 : ℝ) < ((posC k : ℝ) / 2 ^ 96) ^ 2 := by
    apply pow_pos
    apply div_pos _ (by positivity)
    exact_mod_cast posC_pos (by omega)
  have hbound := logb_ratio_bound hpos1 hpos2 (by norm_num)
    (div_ratio_le (by positivity) h1) (div_ratio_ge (by positivity) h2)
  have heq : Real.logb 2 (((posC k : ℝ) / 2 ^ 96) ^ 2) =
      2 * Real.logb 2 ((posC k : ℝ) / 2 ^ 96) := by
    rw [Real.logb_pow]
    norm_num
  rw [heq] at hbound
  have hcast : ((posC (k + 1) : ℝ) / 2 ^ 96) =
      ((posC (k + 1) : Nat) : ℝ) / 2 ^ 96 := by norm_num
  convert hbound using 2
  norm_num
theorem negC_log_step {k : Nat} (hk : k < 18) :
    |Real.logb 2 ((negC (k + 1) : ℝ) / 2 ^ 64) -
      2 * Real.logb 2 ((negC k : ℝ) / 2 ^ 64)| ≤ 3 / 2 / 10 ^ 14 := by
  have hnat := negC_step_nat hk
  have h1 : (negC (k + 1) : ℝ) * 2 ^ 64 * 10 ^ 14 ≤
      (negC k : ℝ) ^ 2 * (10 ^ 14 + 1) := by
    exact_mod_cast hnat.1
  have h2 : (negC k : ℝ) ^ 2 * 10 ^ 14 ≤
      (negC (k + 1) : ℝ) * 2 ^ 64 * (10 ^ 14 + 1) := by
    exact_mod_cast hnat.2
  have hpos1 : (0 : ℝ) < (negC (k + 1) : ℝ) / 2 ^ 64 := by
    apply div_pos _ (by positivity)
    exact_mod_cast negC_pos (by omega)
  have hpos2 : (0 : ℝ) < ((negC k : ℝ) / 2 ^ 64) ^ 2 := by
    apply pow_pos
    apply div_pos _ (by positivity)
    exact_mod_cast negC_pos (by omega)
  have hbound := logb_ratio_bound hpos1 hpos2 (by norm_num)
    (div_ratio_le (by positivity) h1) (div_ratio_ge (by positivity) h2)
  have heq : Real.logb 2 (((negC k : ℝ) / 2 ^ 64) ^ 2) =
      2 * Real.logb 2 ((negC k : ℝ) / 2 ^ 64) := by
    rw [Real.logb_pow]
    norm_num
  rw [heq] at hbound
  convert hbound using 2
  norm_num
theorem posC_log_base :
    |Real.logb 2 ((posC 0 : ℝ) / 2 ^ 96) - beta| ≤ 8 / 10 ^ 14 := by
  have hnat := posC_base_nat
  have h1 : (posC 0 : ℝ) ^ 2 * 10000 * 10 ^ 13 ≤
      10001 * 2 ^ 192 * (10 ^ 13 + 1) := by
    exact_mod_cast hnat.1
  have h2 : (10001 : ℝ) * 2 ^ 192 * 10 ^ 13 ≤
      (posC 0 : ℝ) ^ 2 * 10000 * (10 ^ 13 + 1) := by
    exact_mod_cast hnat.2
  have ha : (0 : ℝ) < ((posC 0 : ℝ) / 2 ^ 96) ^ 2 := by
    apply pow_pos
    apply div_pos _ (by positivity)
    exact_mod_cast posC_pos (by norm_num)
  have hb : (0 : ℝ) < 10001 / 10000 := by norm_num
  have hr1 : ((posC 0 : ℝ) / 2 ^ 96) ^ 2 ≤
      (10001 / 10000) * (1 + 1 / 10 ^ 13) := by
    rw [div_pow]
    field_simp
    nlinarith [h1]
  have hr2 : (10001 / 10000 : ℝ) ≤
      ((posC 0 : ℝ) / 2 ^ 96) ^ 2 * (1 + 1 / 10 ^ 13) := by
    rw [div_pow]
    field_simp
    nlinarith [h2]
  have hbound := logb_ratio_bound ha hb (by norm_num) hr1 hr2
  have heq1 : Real.logb 2 (((posC 0 : ℝ) / 2 ^ 96) ^ 2) =
      2 * Real.logb 2 ((posC 0 : ℝ) / 2 ^ 96) := by
    rw [Real.logb_pow]
    norm_num
  have heq2 : Real.logb 2 (10001 / 10000 : ℝ) = 2 * beta := by
    simp [beta]
    ring
  rw [heq1, heq2] at hbound
  rw [abs_le] at hbound ⊢
  ring_nf at hbound ⊢
  constructor <;> linarith [hbound.1, hbound.2]
theorem negC_log_base :
    |Real.logb 2 ((negC 0 : ℝ) / 2 ^ 64) + beta| ≤ 8 / 10 ^ 14 := by
  have hnat := negC_base_nat
  have h1 : (negC 0 : ℝ) ^ 2 * 10001 * 10 ^ 13 ≤
      10000 * 2 ^ 128 * (10 ^ 13 + 1) := by
    exact_mod_cast hnat.1
  have h2 : (10000 : ℝ) * 2 ^ 128 * 10 ^ 13 ≤
      (negC 0 : ℝ) ^ 2 * 10001 * (10 ^ 13 + 1) := by
    exact_mod_cast hnat.2
  have ha : (0 : ℝ) < ((negC 0 : ℝ) / 2 ^ 64) ^ 2 := by
    apply pow_pos
    apply div_pos _ (by positivity)
    exact_mod_cast negC_pos (by norm_num)
  have hb : (0 : ℝ) < 10000 / 10001 := by norm_num
  have hr1 : ((negC 0 : ℝ) / 2 ^ 64) ^ 2 ≤
      (10000 / 10001) * (1 + 1 / 10 ^ 13) := by
    rw [div_pow]
    field_simp
    nlinarith [h1]
  have hr2 : (10000 / 10001 : ℝ) ≤
      ((negC 0 : ℝ) / 2 ^ 64) ^ 2 * (1 + 1 / 10 ^ 13) := by
    rw [div_pow]
    field_simp
    nlinarith [h2]
  have hbound := logb_ratio_bound ha hb (by norm_num) hr1 hr2
  have heq1 : Real.logb 2 (((negC 0 : ℝ) / 2 ^ 64) ^ 2) =
      2 * Real.logb 2 ((negC 0 : ℝ) / 2 ^ 64) := by
    rw [Real.logb_pow]
    norm_num
  have heq2 : Real.logb 2 (10000 / 10001 : ℝ) = -2 * beta := by
    have h : Real.logb 2 (10000 / 10001 : ℝ) =
        -Real.logb 2 (10001 / 10000 : ℝ) := by
      rw [show (10000 / 10001 : ℝ) = (10001 / 10000)⁻¹ by norm_num,
        Real.logb_inv]
    rw [h]
    simp [beta]
    ring
  rw [heq1, heq2] at hbound
  rw [abs_le] at hbound ⊢
  ring_nf at hbound ⊢
  constructor <;> linarith [hbound.1, hbound.2]
theorem posC_log {k : Nat} (hk : k ≤ 18) :
    |Real.logb 2 ((posC k : ℝ) / 2 ^ 96) - 2 ^ k * beta| ≤
      2 ^ k / 10 ^ 13 - 2 / 10 ^ 14 := by
  induction k with
  | zero =>
    have h := posC_log_base
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | succ k ih =>
    have hk18 : k ≤ 18 := by omega
    have hstep := posC_log_step (show k < 18 by omega)
    have hih := ih hk18
    rw [abs_le] at hstep hih ⊢
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    rw [hpow]
    constructor <;> linarith [hstep.1, hstep.2, hih.1, hih.2]
theorem negC_log {k : Nat} (hk : k ≤ 18) :
    |Real.logb 2 ((negC k : ℝ) / 2 ^ 64) + 2 ^ k * beta| ≤
      2 ^ k / 10 ^ 13 - 2 / 10 ^ 14 := by
  induction k with
  | zero =>
    have h := negC_log_base
    rw [abs_le] at h ⊢
    constructor <;> linarith [h.1, h.2]
  | succ k ih =>
    have hk18 : k ≤ 18 := by omega
    have hstep := negC_log_step (show k < 18 by omega)
    have hih := ih hk18
    rw [abs_le] at hstep hih ⊢
    have hpow : (2 : ℝ) ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    rw [hpow]
    constructor <;> linarith [hstep.1, hstep.2, hih.1, hih.2]
def stepPos (k t r : Nat) : Nat :=
  if t.testBit k then r * posC k / 2 ^ 96 else r
def initPos (t : Nat) : Nat :=
  if t.testBit 0 then posC 0 else 2 ^ 96
def spos (t : Nat) : Nat :=
  stepPos 18 t (stepPos 17 t (stepPos 16 t (stepPos 15 t (stepPos 14 t (stepPos 13 t (stepPos 12 t (stepPos 11 t (stepPos 10 t (stepPos 9 t (stepPos 8 t (stepPos 7 t (stepPos 6 t (stepPos 5 t (stepPos 4 t (stepPos 3 t (stepPos 2 t (stepPos 1 t (initPos t)))))))))))))))))) / 2 ^ 32
def stepNeg (k a r : Nat) : Nat :=
  if a.testBit k then r * negC k / 2 ^ 64 else r
def initNeg (a : Nat) : Nat :=
  if a.testBit 0 then negC 0 else 2 ^ 64
def sneg (a : Nat) : Nat :=
  stepNeg 18 a (stepNeg 17 a (stepNeg 16 a (stepNeg 15 a (stepNeg 14 a (stepNeg 13 a (stepNeg 12 a (stepNeg 11 a (stepNeg 10 a (stepNeg 9 a (stepNeg 8 a (stepNeg 7 a (stepNeg 6 a (stepNeg 5 a (stepNeg 4 a (stepNeg 3 a (stepNeg 2 a (stepNeg 1 a (initNeg a))))))))))))))))))
def sval (t : Int) : Nat :=
  if 0 ≤ t then spos t.toNat else sneg (-t).toNat
theorem sval_min : sval (-443636) = 4295048016 := by decide
theorem sval_max : sval 443636 = 79226673515401279992447579055 := by decide
theorem log_floor_mul_div {r c n : Nat} {X Y E Ec : ℝ}
    (hr : 0 < r) (hc : 0 < c) (hlow : 2 ^ 31 ≤ r * c / 2 ^ n)
    (hlogr : |Real.logb 2 r - X| ≤ E)
    (hlogc : |Real.logb 2 c - Y| ≤ Ec) :
    |Real.logb 2 (((r * c / 2 ^ n : Nat) : ℝ)) - (X + Y - n)| ≤ E + Ec + 1 / 10 ^ 9 := by
  set r' := r * c / 2 ^ n with hr'
  have hr'pos : 0 < r' := by
    have h : (0 : Nat) < 2 ^ 31 := by norm_num
    omega
  have hx1 : (r' : ℝ) ≤ (r * c : ℝ) / 2 ^ n := by
    have h := Nat.cast_div_le (α := ℝ) (m := r * c) (n := 2 ^ n)
    simpa [hr'] using h
  have hx2 : (r * c : ℝ) / 2 ^ n < r' + 1 := by
    have hmod : (r * c) % 2 ^ n < 2 ^ n :=
      Nat.mod_lt _ (by positivity)
    have hdecomp : r * c = 2 ^ n * r' + (r * c) % 2 ^ n := by
      rw [hr']
      exact (Nat.div_add_mod (r * c) (2 ^ n)).symm.trans (by ring)
    have hcast : (r * c : ℝ) = 2 ^ n * r' + ((r * c) % 2 ^ n : Nat) := by
      exact_mod_cast hdecomp
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ n)]
    have hmodr : (((r * c) % 2 ^ n : Nat) : ℝ) < 2 ^ n := by
      exact_mod_cast hmod
    nlinarith [hcast, hmodr]
  have hratio : (r * c : ℝ) / 2 ^ n ≤ r' * (1 + 1 / 2 ^ 31) := by
    have hlowr : (2 : ℝ) ^ 31 ≤ r' := by
      exact_mod_cast hlow
    nlinarith [hx2, hlowr, hr'pos]
  have hbound := logb_ratio_bound
    (show (0 : ℝ) < (r * c : ℝ) / 2 ^ n by positivity)
    (show (0 : ℝ) < r' by exact_mod_cast hr'pos)
    (by norm_num) hratio
    (by
      have h1 : (r' : ℝ) ≤ (r * c : ℝ) / 2 ^ n := hx1
      have h2 : (0 : ℝ) ≤ (r * c : ℝ) / 2 ^ n / 2 ^ 31 := by positivity
      linarith)
  have hlogx : Real.logb 2 ((r * c : ℝ) / 2 ^ n) =
      Real.logb 2 r + Real.logb 2 c - n := by
    rw [Real.logb_div (by positivity) (by positivity),
      Real.logb_mul (by exact_mod_cast hr.ne') (by exact_mod_cast hc.ne'),
      Real.logb_pow]
    simp
  rw [hlogx] at hbound
  rw [abs_le] at hbound hlogr hlogc ⊢
  constructor <;> linarith [hbound.1, hbound.2, hlogr.1, hlogr.2, hlogc.1, hlogc.2]
theorem mod_succ (t k : Nat) :
    t % 2 ^ (k + 1) = t % 2 ^ k + (if t.testBit k then 2 ^ k else 0) := by
  have h1 : t = 2 ^ k * (t / 2 ^ k) + t % 2 ^ k :=
    (Nat.div_add_mod t (2 ^ k)).symm
  have h2 : t % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
  have h3 : t.testBit k = decide ((t / 2 ^ k) % 2 = 1) := by
    by_cases hb : (t / 2 ^ k) % 2 = 1 <;>
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow, hb]
  rw [h3]
  by_cases hb : (t / 2 ^ k) % 2 = 1
  · simp only [hb, decide_true, if_true]
    have h4 : t / 2 ^ k = 2 * ((t / 2 ^ k) / 2) + 1 := by omega
    have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    rw [h5]
    have ht : t = (t % 2 ^ k + 2 ^ k) + (2 * 2 ^ k) * (t / 2 ^ k / 2) := by
      have hexp : (2 * 2 ^ k) * (t / 2 ^ k / 2)
          = 2 ^ k * (2 * (t / 2 ^ k / 2)) := by ring
      have hexp2 : 2 ^ k * (t / 2 ^ k) = 2 ^ k * (2 * (t / 2 ^ k / 2) + 1) := by
        exact congrArg (2 ^ k * ·) h4
      have hexp3 : 2 ^ k * (2 * (t / 2 ^ k / 2) + 1)
          = 2 ^ k * (2 * (t / 2 ^ k / 2)) + 2 ^ k := by ring
      omega
    nth_rewrite 1 [ht]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · simp only [hb, decide_false, Bool.false_eq_true, if_false, add_zero]
    have h4 : (t / 2 ^ k) % 2 = 0 := by omega
    have h5 : 2 ^ (k + 1) = 2 * 2 ^ k := by
      rw [pow_succ]
      ring
    rw [h5]
    have ht : t = t % 2 ^ k + (2 * 2 ^ k) * (t / 2 ^ k / 2) := by
      have hexp : (2 * 2 ^ k) * (t / 2 ^ k / 2)
          = 2 ^ k * (2 * (t / 2 ^ k / 2)) := by ring
      have hexp2 : 2 ^ k * (t / 2 ^ k) = 2 ^ k * (2 * (t / 2 ^ k / 2)) := by
        have h4' : t / 2 ^ k = 2 * (t / 2 ^ k / 2) := by omega
        exact congrArg (2 ^ k * ·) h4'
      have hexp3 : 2 ^ k * (2 * (t / 2 ^ k / 2))
          = (2 * 2 ^ k) * (t / 2 ^ k / 2) := by ring
      omega
    nth_rewrite 1 [ht]
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
theorem posC_ge {k : Nat} (hk : k ≤ 18) : 2 ^ 96 ≤ posC k := by
  have h : ∀ k < 19, 2 ^ 96 ≤ posC k := by decide
  exact h k (by omega)
theorem stepPos_log {k t r : Nat} {E : ℝ} (hk : k ≤ 18)
    (hr : 2 ^ 96 ≤ r)
    (hlog : |Real.logb 2 r - (96 + (((t % 2 ^ k : Nat) : ℝ)) * beta)| ≤ E) :
    |Real.logb 2 (stepPos k t r) - (96 + (((t % 2 ^ (k + 1) : Nat) : ℝ)) * beta)| ≤
      E + 2 ^ k / 10 ^ 13 + 1 / 10 ^ 9 ∧ 2 ^ 96 ≤ stepPos k t r := by
  by_cases hb : t.testBit k
  · have hstep : stepPos k t r = r * posC k / 2 ^ 96 := by
      simp [stepPos, hb]
    have hlow : 2 ^ 96 ≤ r * posC k / 2 ^ 96 := by
      rw [Nat.le_div_iff_mul_le (by positivity)]
      calc 2 ^ 96 * 2 ^ 96 ≤ r * posC k := by
            apply Nat.mul_le_mul hr (posC_ge hk)
        _ = r * posC k := rfl
    have hlogc : |Real.logb 2 (posC k) - (96 + 2 ^ k * beta)| ≤
        2 ^ k / 10 ^ 13 := by
      have h := posC_log hk
      have heq : Real.logb 2 (posC k : ℝ) =
          Real.logb 2 ((posC k : ℝ) / 2 ^ 96) + 96 := by
        rw [Real.logb_div (by exact_mod_cast (posC_pos hk).ne')
          (by positivity), Real.logb_pow]
        simp
      rw [heq]
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1, h.2]
    have hbound := log_floor_mul_div (r := r) (c := posC k) (n := 96)
      (by omega) (posC_pos hk) (by omega) hlog hlogc
    have hmod : t % 2 ^ (k + 1) = t % 2 ^ k + 2 ^ k := by
      simp [mod_succ, hb]
    constructor
    · rw [hstep, hmod]
      push_cast
      rw [abs_le] at hbound ⊢
      push_cast at hbound ⊢
      ring_nf at hbound ⊢
      constructor <;> linarith [hbound.1, hbound.2]
    · rw [hstep]
      exact hlow
  · have hstep : stepPos k t r = r := by
      simp [stepPos, hb]
    have hmod : t % 2 ^ (k + 1) = t % 2 ^ k := by
      simp [mod_succ, hb]
    constructor
    · rw [hstep, hmod]
      have hnonneg : (0 : ℝ) ≤ 2 ^ k / 10 ^ 13 + 1 / 10 ^ 9 := by
        positivity
      linarith [hlog]
    · rw [hstep]
      exact hr
theorem stepNeg_log {k a r : Nat} {E : ℝ} (hk : k ≤ 18) (ha : a ≤ 443636)
    (hE : E ≤ 1 / 10 ^ 7) (hr : 0 < r)
    (hlog : |Real.logb 2 r - (64 - (((a % 2 ^ k : Nat) : ℝ)) * beta)| ≤ E) :
    |Real.logb 2 (stepNeg k a r) - (64 - (((a % 2 ^ (k + 1) : Nat) : ℝ)) * beta)| ≤
      E + 2 ^ k / 10 ^ 13 + 1 / 10 ^ 9 ∧ 0 < stepNeg k a r := by
  by_cases hb : a.testBit k
  · have hstep : stepNeg k a r = r * negC k / 2 ^ 64 := by
      simp [stepNeg, hb]
    have hmod : a % 2 ^ (k + 1) = a % 2 ^ k + 2 ^ k := by
      simp [mod_succ, hb]
    have hlogc : |Real.logb 2 (negC k) - (64 - 2 ^ k * beta)| ≤
        2 ^ k / 10 ^ 13 := by
      have h := negC_log hk
      have heq : Real.logb 2 (negC k : ℝ) =
          Real.logb 2 ((negC k : ℝ) / 2 ^ 64) + 64 := by
        rw [Real.logb_div (by exact_mod_cast (negC_pos hk).ne')
          (by positivity), Real.logb_pow]
        simp
      rw [heq]
      rw [abs_le] at h ⊢
      constructor <;> linarith [h.1, h.2]
    have hlow : 2 ^ 31 ≤ r * negC k / 2 ^ 64 := by
      have hxlog : 31 < Real.logb 2 ((r * negC k : ℝ) / 2 ^ 64) := by
        have heq : Real.logb 2 ((r * negC k : ℝ) / 2 ^ 64) =
            Real.logb 2 r + Real.logb 2 (negC k) - 64 := by
          rw [Real.logb_div (by exact_mod_cast (Nat.mul_pos hr (negC_pos hk)).ne') (by positivity),
            Real.logb_mul (by exact_mod_cast hr.ne')
              (by exact_mod_cast (negC_pos hk).ne'), Real.logb_pow]
          simp
        rw [abs_le] at hlog hlogc
        have hbeta := beta_bounds.2
        have hmodle : ((a % 2 ^ (k + 1) : Nat) : ℝ) ≤ 443636 := by
          have h1 : a % 2 ^ (k + 1) ≤ a := Nat.mod_le a _
          exact_mod_cast le_trans h1 ha
        have hkpow : (2 : ℝ) ^ k ≤ 262144 := by
          have h1 : (2 : ℝ) ^ k ≤ 2 ^ 18 := by
            apply pow_le_pow_right₀ (by norm_num) hk
          norm_num at h1 ⊢
          linarith
        rw [heq]
        have hmodR : ((a % 2 ^ (k + 1) : Nat) : ℝ)
            = ((a % 2 ^ k : Nat) : ℝ) + 2 ^ k := by
          exact_mod_cast hmod
        have hprod : ((a % 2 ^ (k + 1) : Nat) : ℝ) * beta
            ≤ 443636 * (721311456 / 10000000000000) :=
          mul_le_mul hmodle hbeta beta_pos.le (by norm_num)
        nlinarith [hlog.1, hlogc.1, hbeta, hmodle, hkpow, hE, beta_pos,
          hmodR, hprod]
      have hx : (2 : ℝ) ^ 31 ≤ (r * negC k : ℝ) / 2 ^ 64 := by
        by_contra hlt
        push_neg at hlt
        have hltlog : Real.logb 2 ((r * negC k : ℝ) / 2 ^ 64) <
            Real.logb 2 ((2 : ℝ) ^ 31) :=
          Real.logb_lt_logb (by norm_num) (by apply div_pos _ (by positivity); exact_mod_cast Nat.mul_pos hr (negC_pos hk)) hlt
        rw [Real.logb_pow] at hltlog
        simp at hltlog
        linarith
      rw [Nat.le_div_iff_mul_le (by positivity)]
      have hx2 : (2 : ℝ) ^ 31 * 2 ^ 64 ≤ r * negC k := by
        rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 ^ 64)] at hx
        linarith [hx]
      exact_mod_cast hx2
    have hbound := log_floor_mul_div (r := r) (c := negC k) (n := 64)
      hr (negC_pos hk) hlow hlog hlogc
    constructor
    · rw [hstep, hmod]
      push_cast
      rw [abs_le] at hbound ⊢
      push_cast at hbound ⊢
      ring_nf at hbound ⊢
      constructor <;> linarith [hbound.1, hbound.2]
    · rw [hstep]
      omega
  · have hstep : stepNeg k a r = r := by
      simp [stepNeg, hb]
    have hmod : a % 2 ^ (k + 1) = a % 2 ^ k := by
      simp [mod_succ, hb]
    constructor
    · rw [hstep, hmod]
      have hnonneg : (0 : ℝ) ≤ 2 ^ k / 10 ^ 13 + 1 / 10 ^ 9 := by
        positivity
      linarith [hlog]
    · rw [hstep]
      exact hr
theorem initPos_log (t : Nat) :
    |Real.logb 2 (initPos t) - (96 + (((t % 2 ^ 1 : Nat) : ℝ)) * beta)| ≤ 2 / 10 ^ 13 ∧
    2 ^ 96 ≤ initPos t := by
  by_cases hb : t.testBit 0
  · have hmod : t % 2 ^ 1 = 1 := by
      have h := mod_succ t 0
      simp [hb] at h
      omega
    constructor
    · simp [initPos, hb, hmod]
      have h := posC_log_base
      have heq : Real.logb 2 (posC 0 : ℝ) =
          Real.logb 2 ((posC 0 : ℝ) / 2 ^ 96) + 96 := by
        rw [Real.logb_div (by exact_mod_cast (posC_pos (by norm_num)).ne')
          (by positivity), Real.logb_pow]
        simp
      rw [heq]
      have hmodR : ((t % 2 ^ 1 : Nat) : ℝ) = 1 := by exact_mod_cast hmod
      rw [abs_le] at h ⊢
      ring_nf at h ⊢
      norm_num at hmodR
      rw [hmodR] at *
      constructor <;> linarith [h.1, h.2]
    · simp [initPos, hb]
      exact posC_ge (by norm_num)
  · have hmod : t % 2 ^ 1 = 0 := by
      have h := mod_succ t 0
      simp [hb] at h
      omega
    constructor
    · have hmodR : ((t % 2 ^ 1 : Nat) : ℝ) = 0 := by exact_mod_cast hmod
      norm_num at hmodR
      simp [initPos, hb, hmodR]
      have hlog : Real.logb 2 (79228162514264337593543950336 : ℝ) = 96 := by
        rw [show (79228162514264337593543950336 : ℝ) = (2 : ℝ) ^ 96 by norm_num,
          Real.logb_pow]
        simp
      rw [hlog]
      norm_num
    · simp [initPos, hb]
theorem spos_log {t : Nat} (ht : t ≤ 443636) :
    |Real.logb 2 (spos t) - (64 + t * beta)| ≤ 1 / 10 ^ 7 := by
  have h0 := initPos_log t
  have h1 := stepPos_log (k := 1) (t := t) (by norm_num) h0.2 h0.1
  have h2 := stepPos_log (k := 2) (t := t) (by norm_num) h1.2 h1.1
  have h3 := stepPos_log (k := 3) (t := t) (by norm_num) h2.2 h2.1
  have h4 := stepPos_log (k := 4) (t := t) (by norm_num) h3.2 h3.1
  have h5 := stepPos_log (k := 5) (t := t) (by norm_num) h4.2 h4.1
  have h6 := stepPos_log (k := 6) (t := t) (by norm_num) h5.2 h5.1
  have h7 := stepPos_log (k := 7) (t := t) (by norm_num) h6.2 h6.1
  have h8 := stepPos_log (k := 8) (t := t) (by norm_num) h7.2 h7.1
  have h9 := stepPos_log (k := 9) (t := t) (by norm_num) h8.2 h8.1
  have h10 := stepPos_log (k := 10) (t := t) (by norm_num) h9.2 h9.1
  have h11 := stepPos_log (k := 11) (t := t) (by norm_num) h10.2 h10.1
  have h12 := stepPos_log (k := 12) (t := t) (by norm_num) h11.2 h11.1
  have h13 := stepPos_log (k := 13) (t := t) (by norm_num) h12.2 h12.1
  have h14 := stepPos_log (k := 14) (t := t) (by norm_num) h13.2 h13.1
  have h15 := stepPos_log (k := 15) (t := t) (by norm_num) h14.2 h14.1
  have h16 := stepPos_log (k := 16) (t := t) (by norm_num) h15.2 h15.1
  have h17 := stepPos_log (k := 17) (t := t) (by norm_num) h16.2 h16.1
  have h18 := stepPos_log (k := 18) (t := t) (by norm_num) h17.2 h17.1
  have hfinal := log_floor_mul_div (r := stepPos 18 t (stepPos 17 t (stepPos 16 t (stepPos 15 t (stepPos 14 t (stepPos 13 t (stepPos 12 t (stepPos 11 t (stepPos 10 t (stepPos 9 t (stepPos 8 t (stepPos 7 t (stepPos 6 t (stepPos 5 t (stepPos 4 t (stepPos 3 t (stepPos 2 t (stepPos 1 t (initPos t))))))))))))))))))) (c := 1) (n := 32) (Y := 0) (Ec := 0)
    (by omega) (by norm_num) (by omega) h18.1 (by simp)
  have hmod : t % 2 ^ 19 = t := Nat.mod_eq_of_lt (by omega)
  simp only [spos]
  rw [abs_le] at hfinal ⊢
  have hmodR : ((t % 2 ^ 19 : Nat) : ℝ) = t := by exact_mod_cast hmod
  rw [hmodR] at hfinal
  ring_nf at hfinal ⊢
  constructor <;> linarith [hfinal.1, hfinal.2]
theorem initNeg_log (a : Nat) :
    |Real.logb 2 (initNeg a) - (64 - (((a % 2 ^ 1 : Nat) : ℝ)) * beta)| ≤ 2 / 10 ^ 13 ∧
    0 < initNeg a := by
  by_cases hb : a.testBit 0
  · have hmod : a % 2 ^ 1 = 1 := by
      have h := mod_succ a 0
      simp [hb] at h
      omega
    constructor
    · simp [initNeg, hb, hmod]
      have h := negC_log_base
      have heq : Real.logb 2 (negC 0 : ℝ) =
          Real.logb 2 ((negC 0 : ℝ) / 2 ^ 64) + 64 := by
        rw [Real.logb_div (by exact_mod_cast (negC_pos (by norm_num)).ne')
          (by positivity), Real.logb_pow]
        simp
      rw [heq]
      have hmodR : ((a % 2 ^ 1 : Nat) : ℝ) = 1 := by exact_mod_cast hmod
      rw [abs_le] at h ⊢
      ring_nf at h ⊢
      norm_num at hmodR
      rw [hmodR] at *
      constructor <;> linarith [h.1, h.2]
    · simp [initNeg, hb]
      exact negC_pos (by norm_num)
  · have hmod : a % 2 ^ 1 = 0 := by
      have h := mod_succ a 0
      simp [hb] at h
      omega
    constructor
    · have hmodR : ((a % 2 ^ 1 : Nat) : ℝ) = 0 := by exact_mod_cast hmod
      norm_num at hmodR
      simp [initNeg, hb, hmodR]
      have hlog : Real.logb 2 (18446744073709551616 : ℝ) = 64 := by
        rw [show (18446744073709551616 : ℝ) = (2 : ℝ) ^ 64 by norm_num,
          Real.logb_pow]
        simp
      rw [hlog]
      norm_num
    · simp [initNeg, hb]
theorem sneg_log {a : Nat} (ha : a ≤ 443636) :
    |Real.logb 2 (sneg a) - (64 - a * beta)| ≤ 1 / 10 ^ 7 := by
  have h0 := initNeg_log a
  have h1 := stepNeg_log (k := 1) (a := a) (by norm_num) ha (by norm_num) h0.2 h0.1
  have h2 := stepNeg_log (k := 2) (a := a) (by norm_num) ha (by norm_num) h1.2 h1.1
  have h3 := stepNeg_log (k := 3) (a := a) (by norm_num) ha (by norm_num) h2.2 h2.1
  have h4 := stepNeg_log (k := 4) (a := a) (by norm_num) ha (by norm_num) h3.2 h3.1
  have h5 := stepNeg_log (k := 5) (a := a) (by norm_num) ha (by norm_num) h4.2 h4.1
  have h6 := stepNeg_log (k := 6) (a := a) (by norm_num) ha (by norm_num) h5.2 h5.1
  have h7 := stepNeg_log (k := 7) (a := a) (by norm_num) ha (by norm_num) h6.2 h6.1
  have h8 := stepNeg_log (k := 8) (a := a) (by norm_num) ha (by norm_num) h7.2 h7.1
  have h9 := stepNeg_log (k := 9) (a := a) (by norm_num) ha (by norm_num) h8.2 h8.1
  have h10 := stepNeg_log (k := 10) (a := a) (by norm_num) ha (by norm_num) h9.2 h9.1
  have h11 := stepNeg_log (k := 11) (a := a) (by norm_num) ha (by norm_num) h10.2 h10.1
  have h12 := stepNeg_log (k := 12) (a := a) (by norm_num) ha (by norm_num) h11.2 h11.1
  have h13 := stepNeg_log (k := 13) (a := a) (by norm_num) ha (by norm_num) h12.2 h12.1
  have h14 := stepNeg_log (k := 14) (a := a) (by norm_num) ha (by norm_num) h13.2 h13.1
  have h15 := stepNeg_log (k := 15) (a := a) (by norm_num) ha (by norm_num) h14.2 h14.1
  have h16 := stepNeg_log (k := 16) (a := a) (by norm_num) ha (by norm_num) h15.2 h15.1
  have h17 := stepNeg_log (k := 17) (a := a) (by norm_num) ha (by norm_num) h16.2 h16.1
  have h18 := stepNeg_log (k := 18) (a := a) (by norm_num) ha (by norm_num) h17.2 h17.1
  have hmod : a % 2 ^ 19 = a := Nat.mod_eq_of_lt (by omega)
  simp only [sneg]
  rw [abs_le] at h18 ⊢
  have hmodR : ((a % 2 ^ 19 : Nat) : ℝ) = a := by exact_mod_cast hmod
  rw [hmodR] at h18
  ring_nf at h18 ⊢
  constructor <;> linarith [h18.1.1, h18.1.2]
theorem sval_log {t : Int} (hlo : -443636 ≤ t) (hhi : t ≤ 443636) :
    |Real.logb 2 (sval t) - (64 + t * beta)| ≤ 1 / 10 ^ 7 := by
  by_cases ht : 0 ≤ t
  · have h : sval t = spos t.toNat := by simp [sval, ht]
    rw [h]
    have hbound := spos_log (t := t.toNat) (by omega)
    have hcast : (t.toNat : ℝ) = t := by
      exact_mod_cast Int.toNat_of_nonneg ht
    rw [hcast] at hbound
    exact hbound
  · have h : sval t = sneg (-t).toNat := by simp [sval, ht]
    rw [h]
    have hbound := sneg_log (a := (-t).toNat) (by omega)
    have hcast : ((-t).toNat : ℝ) = -t := by
      have h1 : ((-t).toNat : Int) = -t := Int.toNat_of_nonneg (by omega)
      exact_mod_cast h1
    rw [hcast] at hbound
    rw [abs_le] at hbound ⊢
    ring_nf at hbound ⊢
    constructor <;> linarith [hbound.1, hbound.2]
theorem sval_pos {t : Int} (hlo : -443636 ≤ t) (hhi : t ≤ 443636) :
    0 < sval t := by
  by_contra h
  push_neg at h
  have hzero : sval t = 0 := by omega
  have hbound := sval_log hlo hhi
  rw [hzero] at hbound
  simp at hbound
  have hbeta := beta_bounds
  rw [abs_le] at hbound
  have htbeta : |(t : ℝ) * beta| ≤ 32 := by
    rw [abs_mul, abs_of_pos beta_pos]
    have h1 : |(t : ℝ)| ≤ 443636 := by
      rw [abs_le]
      constructor
      · have : (-443636 : ℝ) ≤ t := by exact_mod_cast hlo
        linarith
      · exact_mod_cast hhi
    calc |(t : ℝ)| * beta ≤ 443636 * (721311456 / 10000000000000) :=
          mul_le_mul h1 hbeta.2 beta_pos.le (by norm_num)
    _ ≤ 32 := by norm_num
  rw [abs_le] at htbeta
  nlinarith [hbound.1, hbound.2, htbeta.1, htbeta.2]
theorem sval_gt_of_tick_gt {p : Nat} {t : Int} (hp : 0 < p)
    (hlo : -443636 ≤ t) (hhi : t ≤ 443636)
    (h : (Real.logb 2 p - 64) / beta + 1 / 125 < t) :
    p < sval t := by
  by_contra hle
  push_neg at hle
  have hlogle : Real.logb 2 (sval t) ≤ Real.logb 2 p :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast sval_pos hlo hhi) (by exact_mod_cast hle)
  have hbound := sval_log hlo hhi
  rw [abs_le] at hbound
  have hbeta := beta_bounds
  have hT : (Real.logb 2 p - 64) / beta * beta = Real.logb 2 p - 64 := by
    rw [div_mul_cancel₀ _ beta_pos.ne']
  nlinarith [hlogle, hbound.1, h, hbeta.1, beta_pos, hT]
theorem sval_lt_of_tick_lt {p : Nat} {t : Int} (hp : 0 < p)
    (hlo : -443636 ≤ t) (hhi : t ≤ 443636)
    (h : t ≤ (Real.logb 2 p - 64) / beta - 1 / 125) :
    sval t < p := by
  by_contra hle
  push_neg at hle
  have hlogle : Real.logb 2 p ≤ Real.logb 2 (sval t) :=
    Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast hp) (by exact_mod_cast hle)
  have hbound := sval_log hlo hhi
  rw [abs_le] at hbound
  have hbeta := beta_bounds
  have hT : (Real.logb 2 p - 64) / beta * beta = Real.logb 2 p - 64 := by
    rw [div_mul_cancel₀ _ beta_pos.ne']
  nlinarith [hlogle, hbound.2, h, hbeta.1, beta_pos, hT]
theorem final_of_chars
    (sqrt_char : ∀ t : I32, -443636 ≤ t.val → t.val ≤ 443636 →
      ∃ q : U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t =
          Result.ok q ∧ q.val = sval t.val)
    (tick_char : ∀ p : U128, 4295048016 ≤ p.val →
      p.val ≤ 79226673515401279992447579055 →
      ∃ (ret : I32) (lo hi : Int),
        orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p =
          Result.ok ret ∧
        -443636 ≤ hi ∧ hi ≤ 443636 ∧ lo ≤ hi ∧ hi - lo ≤ 1 ∧
        (lo : ℝ) ≤ (Real.logb 2 p.val - 64) / beta - 1 / 125 ∧
        (Real.logb 2 p.val - 64) / beta + 1 / 125 < hi + 1 ∧
        ((ret.val = hi ∧ (lo = hi ∨ sval hi ≤ p.val)) ∨
          (ret.val = lo ∧ lo < hi ∧ p.val < sval hi)))
    (p : U128) (hlo : 4295048016 ≤ p.val)
    (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p =
        Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t =
          Result.ok q ∧ q.val ≤ p.val) ∧
      ∀ (t' : I32) (q' : U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' =
          Result.ok q' → p.val < q'.val := by
  obtain ⟨ret, lo, hi, hret, hhi_lo, hhi_hi, hlohi, hdiff, hloT, hhiT,
    hbranch⟩ := tick_char p hlo hhi
  have hppos : 0 < p.val := by omega
  have hret_hi : ret.val ≤ hi := by
    rcases hbranch with ⟨h, -⟩ | ⟨h, -, -⟩ <;> omega
  have hret_lo : -443636 ≤ ret.val := by
    rcases hbranch with ⟨h, -⟩ | ⟨h, hlt, hplt⟩
    · omega
    · by_contra hcon
      push_neg at hcon
      have hhi_eq : hi = -443636 := by omega
      rw [hhi_eq, sval_min] at hplt
      omega
  refine ⟨ret, hret, hret_lo, by omega, ?_, ?_⟩
  · obtain ⟨q, hq, hqval⟩ := sqrt_char ret hret_lo (by omega)
    refine ⟨q, hq, ?_⟩
    rw [hqval]
    rcases hbranch with ⟨h, hcase⟩ | ⟨h, -, -⟩
    · rcases hcase with hcase | hcase
      · have hle : sval ret.val < p.val := by
          apply sval_lt_of_tick_lt hppos hret_lo (by omega)
          rw [h, ← hcase]
          exact hloT
        omega
      · rw [h]
        exact hcase
    · have hle : sval ret.val < p.val := by
        apply sval_lt_of_tick_lt hppos hret_lo (by omega)
        rw [h]
        exact hloT
      omega
  · intro t' q' ht' ht'hi hq'
    obtain ⟨q0, hq0, hq0val⟩ := sqrt_char t' (by omega) ht'hi
    rw [hq'] at hq0
    have hqeq : q' = q0 := by
      have h2 := congrArg Result.match hq0
      simp only [Result.match.ok] at h2
      injection h2 with h
    rw [hqeq, hq0val]
    rcases hbranch with ⟨h, -⟩ | ⟨h, hlt, hplt⟩
    · apply sval_gt_of_tick_gt hppos (by omega) ht'hi
      have ht'ge : hi + 1 ≤ t'.val := by omega
      have hcast : (hi : ℝ) + 1 ≤ t'.val := by exact_mod_cast ht'ge
      linarith [hhiT, hcast]
    · by_cases heq : t'.val = hi
      · rw [heq]
        exact hplt
      · apply sval_gt_of_tick_gt hppos (by omega) ht'hi
        have ht'ge : hi + 1 ≤ t'.val := by omega
        have hcast : (hi : ℝ) + 1 ≤ t'.val := by exact_mod_cast ht'ge
        linarith [hhiT, hcast]
theorem spos_eq (t : Nat) :
    spos t = B031.runStep (2 ^ 96) t B031.posPairs (2 ^ 96) / 2 ^ 32 := by
  unfold spos stepPos
  rw [show B031.posPairs = (B031.posPairs.take 18) ++ [(18, posC 18)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => (if t.testBit 18 then z * posC 18 / 2 ^ 96 else z) / 2 ^ 32)
  rw [show (B031.posPairs.take 18) = (B031.posPairs.take 17) ++ [(17, posC 17)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 17 then z * posC 17 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 17) = (B031.posPairs.take 16) ++ [(16, posC 16)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 16 then z * posC 16 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 16) = (B031.posPairs.take 15) ++ [(15, posC 15)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 15 then z * posC 15 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 15) = (B031.posPairs.take 14) ++ [(14, posC 14)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 14 then z * posC 14 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 14) = (B031.posPairs.take 13) ++ [(13, posC 13)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 13 then z * posC 13 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 13) = (B031.posPairs.take 12) ++ [(12, posC 12)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 12 then z * posC 12 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 12) = (B031.posPairs.take 11) ++ [(11, posC 11)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 11 then z * posC 11 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 11) = (B031.posPairs.take 10) ++ [(10, posC 10)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 10 then z * posC 10 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 10) = (B031.posPairs.take 9) ++ [(9, posC 9)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 9 then z * posC 9 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 9) = (B031.posPairs.take 8) ++ [(8, posC 8)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 8 then z * posC 8 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 8) = (B031.posPairs.take 7) ++ [(7, posC 7)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 7 then z * posC 7 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 7) = (B031.posPairs.take 6) ++ [(6, posC 6)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 6 then z * posC 6 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 6) = (B031.posPairs.take 5) ++ [(5, posC 5)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 5 then z * posC 5 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 5) = (B031.posPairs.take 4) ++ [(4, posC 4)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 4 then z * posC 4 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 4) = (B031.posPairs.take 3) ++ [(3, posC 3)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 3 then z * posC 3 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 3) = (B031.posPairs.take 2) ++ [(2, posC 2)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 2 then z * posC 2 / 2 ^ 96 else z)
  rw [show (B031.posPairs.take 2) = (B031.posPairs.take 1) ++ [(1, posC 1)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if t.testBit 1 then z * posC 1 / 2 ^ 96 else z)
  unfold initPos
  rw [show (B031.posPairs.take 1) = [(0, posC 0)] from rfl]
  simp only [B031.runStep, List.nil_append]
  by_cases hb : t.testBit 0 <;> simp [hb, posC]
theorem sneg_eq (a : Nat) :
    sneg a = B031.runStep (2 ^ 64) a B031.negPairs (2 ^ 64) := by
  unfold sneg stepNeg
  rw [show B031.negPairs = (B031.negPairs.take 18) ++ [(18, negC 18)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 18 then z * negC 18 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 18) = (B031.negPairs.take 17) ++ [(17, negC 17)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 17 then z * negC 17 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 17) = (B031.negPairs.take 16) ++ [(16, negC 16)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 16 then z * negC 16 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 16) = (B031.negPairs.take 15) ++ [(15, negC 15)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 15 then z * negC 15 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 15) = (B031.negPairs.take 14) ++ [(14, negC 14)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 14 then z * negC 14 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 14) = (B031.negPairs.take 13) ++ [(13, negC 13)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 13 then z * negC 13 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 13) = (B031.negPairs.take 12) ++ [(12, negC 12)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 12 then z * negC 12 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 12) = (B031.negPairs.take 11) ++ [(11, negC 11)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 11 then z * negC 11 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 11) = (B031.negPairs.take 10) ++ [(10, negC 10)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 10 then z * negC 10 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 10) = (B031.negPairs.take 9) ++ [(9, negC 9)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 9 then z * negC 9 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 9) = (B031.negPairs.take 8) ++ [(8, negC 8)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 8 then z * negC 8 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 8) = (B031.negPairs.take 7) ++ [(7, negC 7)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 7 then z * negC 7 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 7) = (B031.negPairs.take 6) ++ [(6, negC 6)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 6 then z * negC 6 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 6) = (B031.negPairs.take 5) ++ [(5, negC 5)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 5 then z * negC 5 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 5) = (B031.negPairs.take 4) ++ [(4, negC 4)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 4 then z * negC 4 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 4) = (B031.negPairs.take 3) ++ [(3, negC 3)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 3 then z * negC 3 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 3) = (B031.negPairs.take 2) ++ [(2, negC 2)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 2 then z * negC 2 / 2 ^ 64 else z)
  rw [show (B031.negPairs.take 2) = (B031.negPairs.take 1) ++ [(1, negC 1)] from rfl, B031.runStep_snoc]
  apply congrArg (fun z => if a.testBit 1 then z * negC 1 / 2 ^ 64 else z)
  unfold initNeg
  rw [show (B031.negPairs.take 1) = [(0, negC 0)] from rfl]
  simp only [B031.runStep, List.nil_append]
  by_cases hb : a.testBit 0 <;> simp [hb, negC]
theorem sqrt_char (t : I32) (hlo : -443636 ≤ t.val) (hhi : t.val ≤ 443636) :
    ∃ q : U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t =
        Result.ok q ∧ q.val = sval t.val := by
  obtain ⟨q, hq, hqval⟩ := B031.spec_ok_exists (B031.sqrt_spec t hlo hhi)
  refine ⟨q, hq, ?_⟩
  rw [hqval]
  by_cases h : 0 ≤ t.val
  · simp only [h, if_true]
    rw [sval, if_pos h, spos_eq]
  · simp only [h, if_false]
    rw [sval, if_neg h, sneg_eq]
theorem tick_range_of_p {p : Nat} (hlo : 4295048016 ≤ p)
    (hhi : p ≤ 79226673515401279992447579055) :
    -443636 - 1 / 500 ≤ (Real.logb 2 p - 64) / beta ∧
    (Real.logb 2 p - 64) / beta ≤ 443636 + 1 / 500 := by
  have hmin := sval_log (t := -443636) (by norm_num) (by norm_num)
  have hmax := sval_log (t := 443636) (by norm_num) (by norm_num)
  rw [sval_min] at hmin
  rw [sval_max] at hmax
  rw [abs_le] at hmin hmax
  have hloglo : Real.logb 2 4295048016 ≤ Real.logb 2 p :=
    (Real.logb_le_logb (by norm_num) (by exact_mod_cast (by norm_num : 0 < 4295048016)) (by exact_mod_cast (by omega : 0 < p))).mpr (by exact_mod_cast hlo)
  have hloghi : Real.logb 2 p ≤
      Real.logb 2 79226673515401279992447579055 :=
    (Real.logb_le_logb (by norm_num) (by exact_mod_cast (by omega : 0 < p)) (by exact_mod_cast (by norm_num : 0 < 79226673515401279992447579055))).mpr (by exact_mod_cast hhi)
  have hbeta := beta_bounds
  constructor
  · rw [le_div_iff₀ beta_pos]
    nlinarith [hmin.1, hloglo, hbeta.1, beta_pos]
  · rw [div_le_iff₀ beta_pos]
    nlinarith [hmax.2, hloghi, hbeta.1, beta_pos]
theorem lo_hi_bounds {p : Nat} {A lo hi : Int}
    (hp : 4295048016 ≤ p) (hp2 : p ≤ 79226673515401279992447579055)
    (hAlo : Real.logb 2 p - 64 - 1 / 16384 - 1 / 10 ^ 9 ≤ A / 2 ^ 32)
    (hAhi : (A : ℝ) / 2 ^ 32 ≤ Real.logb 2 p - 64 + 1 / 10 ^ 9)
    (hlo : lo = ⌊(A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) -
      184467440737095516 / 2 ^ 64⌋)
    (hhi : hi = ⌊(A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) +
      15793534762490258745 / 2 ^ 64⌋) :
    -443636 ≤ hi ∧ hi ≤ 443636 ∧ lo ≤ hi ∧ hi - lo ≤ 1 ∧
    (lo : ℝ) ≤ (Real.logb 2 p - 64) / beta - 1 / 125 ∧
    (Real.logb 2 p - 64) / beta + 1 / 125 < hi + 1 := by
  set L : ℝ := Real.logb 2 p - 64 with hL
  set T : ℝ := L / beta with hT
  set M : ℝ := 59543866431248 / 2 ^ 32 with hM
  set approx : ℝ := (A : ℝ) / 2 ^ 32 * M with happrox
  have hbeta := beta_bounds
  have hMbeta := mul_beta_close
  rw [abs_le] at hMbeta
  have hTrange := tick_range_of_p hp hp2
  have hLbound : -33 ≤ L ∧ L ≤ 33 := by
    have h1 : T * beta = L := by
      rw [hT, div_mul_cancel₀ _ beta_pos.ne']
    constructor <;> nlinarith [hTrange.1, hTrange.2, hbeta.1, hbeta.2, beta_pos, h1]
  have happrox_lo : T - 847 / 1000 ≤ approx := by
    have h1 : approx - T = ((A : ℝ) / 2 ^ 32 - L) * M + L * (M - 1 / beta) := by
      rw [happrox, hT]
      field_simp [beta_pos.ne']
      ring
    have h2 : (M - 1 / beta) * beta = M * beta - 1 := by
      field_simp [beta_pos.ne']
    nlinarith [h1, h2, hAlo, hAhi, hMbeta.1, hMbeta.2, hbeta.1, hbeta.2,
      beta_pos, hLbound.1, hLbound.2]
  have happrox_hi : approx ≤ T + 1 / 1000 := by
    have h1 : approx - T = ((A : ℝ) / 2 ^ 32 - L) * M + L * (M - 1 / beta) := by
      rw [happrox, hT]
      field_simp [beta_pos.ne']
      ring
    have h2 : (M - 1 / beta) * beta = M * beta - 1 := by
      field_simp [beta_pos.ne']
    nlinarith [h1, h2, hAlo, hAhi, hMbeta.1, hMbeta.2, hbeta.1, hbeta.2,
      beta_pos, hLbound.1, hLbound.2]
  have hlo_le : (lo : ℝ) ≤ approx - 99 / 10000 := by
    rw [hlo]
    have h := Int.floor_le ((A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) -
      184467440737095516 / 2 ^ 64)
    rw [← hM, ← happrox] at h
    norm_num at ⊢
    linarith [h]
  have hlo_gt : approx - 1 / 100 - 1 < lo := by
    rw [hlo]
    have h := Int.lt_floor_add_one ((A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) -
      184467440737095516 / 2 ^ 64)
    rw [← hM, ← happrox] at h
    norm_num at ⊢
    linarith [h]
  have hhi_le : (hi : ℝ) ≤ approx + 8562 / 10000 := by
    rw [hhi]
    have h := Int.floor_le ((A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) +
      15793534762490258745 / 2 ^ 64)
    rw [← hM, ← happrox] at h
    norm_num at ⊢
    linarith [h]
  have hhi_gt : approx + 8561 / 10000 - 1 < hi := by
    rw [hhi]
    have h := Int.lt_floor_add_one ((A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) +
      15793534762490258745 / 2 ^ 64)
    rw [← hM, ← happrox] at h
    norm_num at ⊢
    linarith [h]
  have hhi_lo : -443636 ≤ hi := by
    by_contra hcon
    push Not at hcon
    have hcast : (hi : ℝ) ≤ -443637 := by exact_mod_cast (by omega : hi ≤ -443637)
    linarith
  have hhi_hi : hi ≤ 443636 := by
    by_contra hcon
    push Not at hcon
    have hcast : (443637 : ℝ) ≤ hi := by exact_mod_cast (by omega : 443637 ≤ hi)
    linarith
  have hlohi : lo ≤ hi := by
    by_contra hcon
    push Not at hcon
    have hcast : (hi : ℝ) + 1 ≤ lo := by exact_mod_cast (by omega : hi + 1 ≤ lo)
    linarith
  have hdiff : hi - lo ≤ 1 := by
    by_contra hcon
    push Not at hcon
    have hcast : (2 : ℝ) ≤ hi - lo := by exact_mod_cast (by omega : 2 ≤ hi - lo)
    linarith
  refine ⟨hhi_lo, hhi_hi, hlohi, hdiff, by
    show (lo : ℝ) ≤ T - 1 / 125
    linarith, by
    show T + 1 / 125 < hi + 1
    linarith⟩
theorem tick_loop_spec (theta : ℝ) (bit : Std.I128) (precision : Std.U32)
    (F : Std.I128) (r : Std.U128)
    (hprec : precision.val ≤ 14)
    (hbit : bit.val = (2 : Int) ^ (63 - precision.val))
    (hr : 2 ^ 63 ≤ r.val ∧ r.val < 2 ^ 64)
    (hF : 0 ≤ F.val ∧ F.val + 2 * bit.val ≤ (2 : Int) ^ 64)
    (hlog : |Real.logb 2 r.val - 63 -
      2 ^ precision.val * (theta - (F.val : ℝ) / 2 ^ 64)| ≤ ((2 : ℝ) ^ precision.val - 1) / 10 ^ 18) :
    math.tick_math.tick_index_from_sqrt_price_loop bit precision F r
      ⦃ F' => 0 ≤ F'.val ∧ F'.val < (2 : Int) ^ 64 ∧
        -1 / 10 ^ 12 ≤ theta - (F'.val : ℝ) / 2 ^ 64 ∧
        theta - (F'.val : ℝ) / 2 ^ 64 ≤ 1 / 16384 + 1 / 10 ^ 12 ⦄ := by
  unfold math.tick_math.tick_index_from_sqrt_price_loop
  apply loop.spec_decr_nat (fun st => 14 - st.2.1.val)
    (fun st => st.2.1.val ≤ 14 ∧ st.1.val = (2 : Int) ^ (63 - st.2.1.val) ∧
      2 ^ 63 ≤ st.2.2.2.val ∧ st.2.2.2.val < 2 ^ 64 ∧
      0 ≤ st.2.2.1.val ∧ st.2.2.1.val + 2 * st.1.val ≤ (2 : Int) ^ 64 ∧
      |Real.logb 2 st.2.2.2.val - 63 -
        2 ^ st.2.1.val * (theta - (st.2.2.1.val : ℝ) / 2 ^ 64)| ≤
        ((2 : ℝ) ^ st.2.1.val - 1) / 10 ^ 18)
    _ _ _ ?_ ⟨hprec, hbit, hr.1, hr.2, hF.1, hF.2, hlog⟩
  rintro ⟨bit, precision, F, r⟩ ⟨hprec, hbit, hr1, hr2, hF1, hF2, hlog⟩
  dsimp only at hprec hbit hr1 hr2 hF1 hF2 hlog
  unfold math.tick_math.tick_index_from_sqrt_price_loop.body
  step*
  · -- bit * i1 min
    have his : is_r_more_than_two.val ≤ 1 := by
      rw [is_r_more_than_two_post, r1_post, Nat.shiftRight_eq_div_pow]
      have hlt : r.val * r.val < 2 ^ 128 := by
        calc r.val * r.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr2 hr2
        _ = 2 ^ 128 := by norm_num
      have h2 : (2 : Nat) * 2 ^ 127 = 2 ^ 128 := by norm_num
      have hdiv : r.val * r.val / 2 ^ 127 < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 127)).mpr (by omega)
      omega
    have hi1 : i1.val = is_r_more_than_two.val := by
      rw [i1_post]
      have hcase : is_r_more_than_two.val = 0 ∨ is_r_more_than_two.val = 1 := by omega
      rcases hcase with h0 | h1
      · have : is_r_more_than_two = 0#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h0]
        simp [this]
      · have : is_r_more_than_two = 1#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h1]
        simp [this]
    have hbitpos : 0 < bit.val := by
      rw [hbit]
      positivity
    have hmax : Std.I128.min ≤ -(2 : Int) ^ 64 := by
      simp [Std.I128.min, Std.IScalar.min, Std.I128.numBits]
    nlinarith [his, hi1, hbitpos, hF2, hmax]
  · have his : is_r_more_than_two.val ≤ 1 := by
      rw [is_r_more_than_two_post, r1_post, Nat.shiftRight_eq_div_pow]
      have hlt : r.val * r.val < 2 ^ 128 := by
        calc r.val * r.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr2 hr2
        _ = 2 ^ 128 := by norm_num
      have h2 : (2 : Nat) * 2 ^ 127 = 2 ^ 128 := by norm_num
      have hdiv : r.val * r.val / 2 ^ 127 < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 127)).mpr (by omega)
      omega
    have hi1 : i1.val = is_r_more_than_two.val := by
      rw [i1_post]
      have hcase : is_r_more_than_two.val = 0 ∨ is_r_more_than_two.val = 1 := by omega
      rcases hcase with h0 | h1
      · have : is_r_more_than_two = 0#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h0]
        simp [this]
      · have : is_r_more_than_two = 1#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h1]
        simp [this]
    have hbitpos : 0 < bit.val := by
      rw [hbit]
      positivity
    have hmax : (2 : Int) ^ 64 ≤ Std.I128.max := by
      simp [Std.I128.max, Std.IScalar.max, Std.I128.numBits]
    nlinarith [his, hi1, hbitpos, hF2, hmax]
  · have his : is_r_more_than_two.val ≤ 1 := by
      rw [is_r_more_than_two_post, r1_post, Nat.shiftRight_eq_div_pow]
      have hlt : r.val * r.val < 2 ^ 128 := by
        calc r.val * r.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr2 hr2
        _ = 2 ^ 128 := by norm_num
      have h2 : (2 : Nat) * 2 ^ 127 = 2 ^ 128 := by norm_num
      have hdiv : r.val * r.val / 2 ^ 127 < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 127)).mpr (by omega)
      omega
    have hi1 : i1.val = is_r_more_than_two.val := by
      rw [i1_post]
      have hcase : is_r_more_than_two.val = 0 ∨ is_r_more_than_two.val = 1 := by omega
      rcases hcase with h0 | h1
      · have : is_r_more_than_two = 0#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h0]
        simp [this]
      · have : is_r_more_than_two = 1#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h1]
        simp [this]
    have hbitpos : 0 < bit.val := by
      rw [hbit]
      positivity
    have hmax : (2 : Int) ^ 64 ≤ Std.I128.max := by
      simp [Std.I128.max, Std.IScalar.max, Std.I128.numBits]
    nlinarith [his, hi1, hbitpos, hF1, hF2, hmax, i2_post]
  · -- continue invariant
    have hprec14 : precision.val < 14 := by
      have h := ‹precision < math.tick_math.BIT_PRECISION›
      simp [math.tick_math.BIT_PRECISION] at h
      exact h
    have his_eq : is_r_more_than_two.val = r.val * r.val / 2 ^ 127 := by
      rw [is_r_more_than_two_post, r1_post, Nat.shiftRight_eq_div_pow]
    have his_le : is_r_more_than_two.val ≤ 1 := by
      rw [his_eq]
      have hlt : r.val * r.val < 2 ^ 128 := by
        calc r.val * r.val < 2 ^ 64 * 2 ^ 64 :=
              Nat.mul_lt_mul'' hr2 hr2
        _ = 2 ^ 128 := by norm_num
      have h2 : (2 : Nat) * 2 ^ 127 = 2 ^ 128 := by norm_num
      have hdiv : r.val * r.val / 2 ^ 127 < 2 :=
        (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ 127)).mpr (by omega)
      omega
    have hi1 : i1.val = is_r_more_than_two.val := by
      rw [i1_post]
      have hcase : is_r_more_than_two.val = 0 ∨ is_r_more_than_two.val = 1 := by omega
      rcases hcase with h0 | h1
      · have : is_r_more_than_two = 0#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h0]
        simp [this]
      · have : is_r_more_than_two = 1#u128 := by
          apply Std.UScalar.eq_of_val_eq
          simp [h1]
        simp [this]
    have hr2_eq : r2.val = r.val * r.val / 2 ^ (63 + is_r_more_than_two.val) := by
      rw [r2_post, r1_post, i_post, Nat.shiftRight_eq_div_pow]
    have hr2_lo : 2 ^ 63 ≤ r2.val := by
      rw [hr2_eq]
      rw [Nat.le_div_iff_mul_le (by positivity)]
      by_cases his : is_r_more_than_two.val = 0
      · rw [his]
        calc 2 ^ 63 * 2 ^ (63 + 0) = 2 ^ 63 * 2 ^ 63 := by norm_num
        _ ≤ r.val * r.val := Nat.mul_le_mul hr1 hr1
      · have his1 : is_r_more_than_two.val = 1 := by omega
        rw [his1]
        have hge : 2 ^ 127 ≤ r.val * r.val := by
          by_contra hcon
          push Not at hcon
          have : r.val * r.val / 2 ^ 127 = 0 := Nat.div_eq_of_lt hcon
          omega
        calc 2 ^ 63 * 2 ^ (63 + 1) = 2 ^ 127 := by norm_num
        _ ≤ r.val * r.val := hge
    have hr2_hi : r2.val < 2 ^ 64 := by
      rw [hr2_eq]
      apply Nat.div_lt_of_lt_mul
      by_cases his : is_r_more_than_two.val = 0
      · rw [his]
        have hlt : r.val * r.val < 2 ^ 127 := by
          by_contra hcon
          push Not at hcon
          have : 1 ≤ r.val * r.val / 2 ^ 127 :=
            Nat.one_le_div_iff (by positivity) |>.mpr hcon
          omega
        calc r.val * r.val < 2 ^ 127 := hlt
        _ = 2 ^ 64 * 2 ^ (63 + 0) := by norm_num
      · have his1 : is_r_more_than_two.val = 1 := by omega
        rw [his1]
        calc r.val * r.val < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' hr2 hr2
        _ = 2 ^ 64 * 2 ^ (63 + 1) := by norm_num
    have hbit1 : bit1.val = (2 : Int) ^ (63 - (precision.val + 1)) := by
      rw [bit1_post, hbit]
      rw [Int.shiftRight_eq_div_pow]
      rw [show (63 - precision.val) = (63 - (precision.val + 1)) + 1 by omega,
        pow_succ]
      norm_num
    have hF' : log2p_fraction_x641.val = F.val + bit.val * is_r_more_than_two.val := by
      rw [log2p_fraction_x641_post, i2_post, hi1]
    have hlogstep : |Real.logb 2 r2.val -
        (2 * Real.logb 2 r.val - (63 + is_r_more_than_two.val))| ≤ 1 / 10 ^ 18 := by
      have hbound := logb_ratio_bound
        (a := (r2.val : ℝ)) (b := (r.val : ℝ) ^ 2 / 2 ^ (63 + is_r_more_than_two.val))
        (d := 1 / 2 ^ 62)
        (by exact_mod_cast (by omega : 0 < r2.val))
        (by positivity) (by norm_num)
        (by
          rw [hr2_eq]
          have h := Nat.cast_div_le (α := ℝ) (m := r.val * r.val)
            (n := 2 ^ (63 + is_r_more_than_two.val))
          push_cast at h
          have hbpos : (0 : ℝ) ≤ (r.val : ℝ) ^ 2 / 2 ^ (63 + is_r_more_than_two.val) := by
            positivity
          have hdpos : (0 : ℝ) ≤ 1 / 2 ^ 62 := by norm_num
          have hsq : (r.val : ℝ) ^ 2 = r.val * r.val := by ring
          rw [hsq]
          nlinarith [h, hbpos, hdpos, mul_nonneg hbpos hdpos])
        (by
          rw [hr2_eq]
          have hmod : (r.val * r.val) % 2 ^ (63 + is_r_more_than_two.val)
              < 2 ^ (63 + is_r_more_than_two.val) :=
            Nat.mod_lt _ (by positivity)
          have hdecomp : r.val * r.val =
              2 ^ (63 + is_r_more_than_two.val) *
                (r.val * r.val / 2 ^ (63 + is_r_more_than_two.val)) +
              (r.val * r.val) % 2 ^ (63 + is_r_more_than_two.val) :=
            (Nat.div_add_mod _ _).symm
          have hcast : (r.val : ℝ) ^ 2 =
              2 ^ (63 + is_r_more_than_two.val) *
                ((r.val * r.val / 2 ^ (63 + is_r_more_than_two.val) : Nat) : ℝ) +
              ((r.val * r.val) % 2 ^ (63 + is_r_more_than_two.val) : Nat) := by
            have h := congrArg (Nat.cast (R := ℝ)) hdecomp
            push_cast at h
            nlinarith [h]
          have hmodr : (((r.val * r.val) %
              2 ^ (63 + is_r_more_than_two.val) : Nat) : ℝ)
              < 2 ^ (63 + is_r_more_than_two.val) := by
            exact_mod_cast hmod
          have hr2r : (2 : ℝ) ^ 63 ≤ r2.val := by exact_mod_cast hr2_lo
          rw [div_le_iff₀ (by positivity : (0 : ℝ) <
            2 ^ (63 + is_r_more_than_two.val))]
          push_cast
          have hr2cast : ((r.val * r.val / 2 ^ (63 + is_r_more_than_two.val) : Nat) : ℝ)
              = r2.val := by rw [← hr2_eq]
          nlinarith [hcast, hmodr, hr2r, hr2cast])
      have heq : Real.logb 2 ((r.val : ℝ) ^ 2 /
          2 ^ (63 + is_r_more_than_two.val)) =
          2 * Real.logb 2 r.val - (63 + is_r_more_than_two.val) := by
        rw [Real.logb_div (by positivity) (by positivity), Real.logb_pow,
          Real.logb_pow]
        norm_num
      rw [heq] at hbound
      have hcast : ((r2.val : ℝ)) = r2.val := by norm_num
      rw [hcast] at hbound
      linarith [hbound]
    refine ⟨by omega, by rw [precision1_post]; exact hbit1, hr2_lo, hr2_hi,
      by
        rw [hF']
        have hbp : 0 < bit.val := by rw [hbit]; positivity
        nlinarith [hF1, hbp, his_le], by
        rw [hF', hbit1, hbit]
        have hbp : 0 < bit.val := by rw [hbit]; positivity
        have hbitrel : bit.val = 2 * (2 : Int) ^ (63 - (precision.val + 1)) := by
          rw [hbit, show (63 - precision.val) = (63 - (precision.val + 1)) + 1 by omega,
            pow_succ]
          ring
        rw [show 63 - (precision.val + 1) = 62 - precision.val by omega] at hbitrel
        by_cases his : is_r_more_than_two.val = 0 <;> simp [his] <;>
          nlinarith [hF2, hbp, hbitrel], by
        rw [precision1_post, hF']
        rw [abs_le] at hlog hlogstep ⊢
        have hbitR : (bit.val : ℝ) = 2 ^ (63 - precision.val) := by
          rw [hbit]
          push_cast
          ring
        have hpow : (2 : ℝ) ^ (precision.val + 1) = 2 * 2 ^ precision.val := by
          rw [pow_succ]
          ring
        rw [hpow]
        push_cast
        have hprod : (2 : ℝ) ^ precision.val * bit.val = 2 ^ 63 := by
          rw [hbitR, ← pow_add]
          congr 1
          omega
        have hterm : 2 * (2 : ℝ) ^ precision.val *
            ((bit.val : ℝ) * is_r_more_than_two.val / 2 ^ 64) =
            is_r_more_than_two.val := by
          field_simp
          have h := congrArg (fun z : ℝ => 2 * z * is_r_more_than_two.val) hprod
          nlinarith [h]
        have key : Real.logb 2 r2.val - 63 -
            2 * (2 : ℝ) ^ precision.val *
              (theta - ((F.val : ℝ) + bit.val * is_r_more_than_two.val) / 2 ^ 64) =
            (Real.logb 2 r2.val - (2 * Real.logb 2 r.val -
              (63 + is_r_more_than_two.val))) +
            2 * (Real.logb 2 r.val - 63 -
              (2 : ℝ) ^ precision.val * (theta - (F.val : ℝ) / 2 ^ 64)) := by
          linear_combination hterm
        constructor <;> linarith [hlog.1, hlog.2, hlogstep.1, hlogstep.2, key],
          by omega⟩
  · -- done, precision = 14
    have hprec14 : precision.val = 14 := by
      have h := ‹¬precision < math.tick_math.BIT_PRECISION›
      simp [math.tick_math.BIT_PRECISION] at h
      omega
    have hlogr : 63 ≤ Real.logb 2 r.val ∧ Real.logb 2 r.val < 64 := by
      constructor
      · have h : Real.logb 2 ((2 : ℝ) ^ 63) ≤ Real.logb 2 r.val :=
          (Real.logb_le_logb (show (1 : ℝ) < 2 by norm_num)
            (show (0 : ℝ) < 2 ^ 63 by norm_num)
            (show (0 : ℝ) < r.val by exact_mod_cast (by omega : 0 < r.val))).mpr
            (by exact_mod_cast hr1)
        rw [Real.logb_pow] at h
        simpa using h
      · have h : Real.logb 2 r.val < Real.logb 2 ((2 : ℝ) ^ 64) :=
          Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num)
            (show (0 : ℝ) < r.val by exact_mod_cast (by omega : 0 < r.val))
            (by exact_mod_cast hr2)
        rw [Real.logb_pow] at h
        simpa using h
    refine ⟨hF1, by
      have hbp : 0 < bit.val := by rw [hbit]; positivity
      nlinarith [hF2, hbp], by
      rw [hprec14] at hlog
      rw [abs_le] at hlog
      norm_num at hlog
      constructor <;> linarith [hlog.1, hlog.2, hlogr.1, hlogr.2]⟩
  · -- done, bit ≤ 0 impossible
    have hbitpos : 0 < bit.val := by
      rw [hbit]
      positivity
    have h := ‹¬bit > 0#i128›
    simp at h
    omega
theorem leading_zeros_u128_spec (w : Std.U128) (hw : w.val ≠ 0) :
    (core.num.U128.leading_zeros w).val < 128 ∧
    2 ^ (127 - (core.num.U128.leading_zeros w).val) ≤ w.val ∧
    w.val < 2 ^ (128 - (core.num.U128.leading_zeros w).val) := by
  have hbv : w.bv ≠ 0 := by
    intro hb
    apply hw
    have h1 : w.val = w.bv.toNat := rfl
    rw [h1, hb]
    rfl
  have hlog_le : Nat.log 2 w.val ≤ 127 := by
    by_contra hc
    push_neg at hc
    have h1 : 2 ^ 128 ≤ 2 ^ Nat.log 2 w.val :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Nat.log 2 w.val ≤ w.val :=
      Nat.pow_log_le_self 2 (by omega)
    have h3 := w.hBounds
    simp at h3
    omega
  have hval : (core.num.U128.leading_zeros w).val
      = 128 - Nat.log 2 w.val - 1 := by
    simp only [core.num.U128.leading_zeros, Aeneas.Std.BitVec.leadingZeros,
      hbv, if_false]
    have hlt2 : 128 - Nat.log 2 w.val - 1 < 2 ^ 32 := by omega
    show (128 - Nat.log 2 w.val - 1) % 2 ^ 32 = 128 - Nat.log 2 w.val - 1
    exact Nat.mod_eq_of_lt hlt2
  have hpow1 : 2 ^ Nat.log 2 w.val ≤ w.val := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : w.val < 2 ^ (Nat.log 2 w.val + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) w.val
  rw [hval]
  constructor
  · omega
  constructor
  · have e : 127 - (128 - Nat.log 2 w.val - 1) = Nat.log 2 w.val := by omega
    rw [e]
    exact hpow1
  · have e : 128 - (128 - Nat.log 2 w.val - 1) = Nat.log 2 w.val + 1 := by omega
    rw [e]
    exact hpow2
theorem tick_char (p : Std.U128) (hlo : 4295048016 ≤ p.val)
    (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ (ret : Std.I32) (lo hi : Int),
      math.tick_math.tick_index_from_sqrt_price p = Result.ok ret ∧
      -443636 ≤ hi ∧ hi ≤ 443636 ∧ lo ≤ hi ∧ hi - lo ≤ 1 ∧
      (lo : ℝ) ≤ (Real.logb 2 p.val - 64) / beta - 1 / 125 ∧
      (Real.logb 2 p.val - 64) / beta + 1 / 125 < hi + 1 ∧
      ((ret.val = hi ∧ (lo = hi ∨ sval hi ≤ p.val)) ∨
        (ret.val = lo ∧ lo < hi ∧ p.val < sval hi)) := by
  have hppos : p.val ≠ 0 := by omega
  have hlz := leading_zeros_u128_spec p hppos
  have hwp : math.tick_math.tick_index_from_sqrt_price p ⦃ ret =>
      ∃ lo hi : Int, -443636 ≤ hi ∧ hi ≤ 443636 ∧ lo ≤ hi ∧ hi - lo ≤ 1 ∧
      (lo : ℝ) ≤ (Real.logb 2 p.val - 64) / beta - 1 / 125 ∧
      (Real.logb 2 p.val - 64) / beta + 1 / 125 < hi + 1 ∧
      ((ret.val = hi ∧ (lo = hi ∨ sval hi ≤ p.val)) ∨
        (ret.val = lo ∧ lo < hi ∧ p.val < sval hi)) ⦄ := by
    have _st_tick_loop_spec := @tick_loop_spec
    have _st_sqrt_spec := @B031.sqrt_spec
    unfold math.tick_math.tick_index_from_sqrt_price
    step*
    · have hi2 : i2.val = msb.val := by
        rw [i2_post]
        have hcase : msb.val ≤ 127 := by
          rw [msb_post, i1_post]
          omega
        have hmsb128 : msb.val < 128 := by omega
        simp only [UScalar.hcast, IScalar.val, BitVec.toInt, BitVec.zeroExtend,
          BitVec.toNat_setWidth]
        have h1 : msb.val < 2 ^ 128 := by
          calc msb.val < 128 := hmsb128
          _ < 2 ^ 128 := by norm_num
        have hmod : msb.bv.toNat % 2 ^ 128 = msb.val := Nat.mod_eq_of_lt h1
        rw [show IScalarTy.I128.numBits = 128 from rfl, hmod]
        split_ifs with hcond
        · rfl
        · omega
      rw [hi2]
      have hmin : Std.I128.min ≤ -128 := by
        simp [Std.I128.min, Std.I128.numBits]
      show Std.I128.min ≤ (msb.val : Int) - 64
      omega
    · -- common facts
      have hi2 : i2.val = msb.val := by
        rw [i2_post]
        have hmsb128 : msb.val < 128 := by
          rw [msb_post, i1_post]
          omega
        simp only [UScalar.hcast, IScalar.val, BitVec.toInt, BitVec.zeroExtend,
          BitVec.toNat_setWidth]
        have h1 : msb.val < 2 ^ 128 := by
          calc msb.val < 128 := hmsb128
          _ < 2 ^ 128 := by norm_num
        have hmod : msb.bv.toNat % 2 ^ 128 = msb.val := Nat.mod_eq_of_lt h1
        rw [show IScalarTy.I128.numBits = 128 from rfl, hmod]
        split_ifs with hcond
        · rfl
        · omega
      have hmsb_eq : msb.val = 127 - (core.num.U128.leading_zeros p).val := by
        rw [msb_post, i1_post, i_post]
        omega
      have hpow_lo : 2 ^ msb.val ≤ p.val := by
        have h := hlz.2.1
        rw [show 127 - (core.num.U128.leading_zeros p).val = msb.val by omega] at h
        exact h
      have hpow_hi : p.val < 2 ^ (msb.val + 1) := by
        have h := hlz.2.2
        rw [show 128 - (core.num.U128.leading_zeros p).val = msb.val + 1 by omega] at h
        exact h
      have hmsb_lo : 32 ≤ msb.val := by
        by_contra hcon
        push Not at hcon
        have h1 : 2 ^ (msb.val + 1) ≤ 2 ^ 32 :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1
        omega
      have hmsb_hi : msb.val ≤ 96 := by
        by_contra hcon
        push Not at hcon
        have h1 : 2 ^ 97 ≤ 2 ^ msb.val :=
          Nat.pow_le_pow_right (by norm_num) (by omega)
        norm_num at h1
        omega
      have hinteger : log2p_integer_x32.val = (msb.val - 64) * 2 ^ 32 := by
        rw [log2p_integer_x32_post, i3_post, hi2]
        have hshift : ((msb.val : Int) - 64) <<< 32 =
            ((msb.val : Int) - 64) * 2 ^ 32 := by
          rw [Int.shiftLeft_eq]
        rw [hshift]
        have h1 : (32 : Int) ≤ msb.val := by exact_mod_cast hmsb_lo
        have h2 : (msb.val : Int) ≤ 96 := by exact_mod_cast hmsb_hi
        have hsize : Std.I128.size = 2 ^ 128 := by
          norm_num [Std.I128.size, Std.IScalar.size, Std.I128.numBits]
        rw [hsize, Int.bmod_eq_of_le (by norm_num; nlinarith)
          (by norm_num; nlinarith)]
      have htail : ∀ F : Std.I128, 0 ≤ F.val → F.val < (2 : Int) ^ 64 →
          Real.logb 2 p.val - 64 - 1 / 16384 - 1 / 10 ^ 9 ≤
            (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 →
          (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 ≤
            Real.logb 2 p.val - 64 + 1 / 10 ^ 9 →
          (do
            let log2p_fraction_x32 ← F >>> 32#i32
            let log2p_x32 ← log2p_integer_x32 + log2p_fraction_x32
            let logbp_x64 ← log2p_x32 * math.tick_math.LOG_B_2_X32
            let i4 ← logbp_x64 - math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64
            let i5 ← i4 >>> 64#i32
            let r1 ← I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i5
            let tick_low ← core.result.Result.unwrap
              core.num.error.TryFromIntError.Insts.CoreFmtDebug r1
            let i6 ← logbp_x64 + math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64
            let i7 ← i6 >>> 64#i32
            let r2 ← I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i7
            let tick_high ← core.result.Result.unwrap
              core.num.error.TryFromIntError.Insts.CoreFmtDebug r2
            if tick_low = tick_high then ok tick_low
            else do
              let actual_tick_high_sqrt_price_x64 ←
                math.tick_math.sqrt_price_from_tick_index tick_high
              if actual_tick_high_sqrt_price_x64 ≤ p then ok tick_high
              else ok tick_low) ⦃ ret =>
            ∃ lo hi : Int, -443636 ≤ hi ∧ hi ≤ 443636 ∧ lo ≤ hi ∧
            hi - lo ≤ 1 ∧
            (lo : ℝ) ≤ (Real.logb 2 p.val - 64) / beta - 1 / 125 ∧
            (Real.logb 2 p.val - 64) / beta + 1 / 125 < hi + 1 ∧
            ((ret.val = hi ∧ (lo = hi ∨ sval hi ≤ p.val)) ∨
              (ret.val = lo ∧ lo < hi ∧ p.val < sval hi)) ⦄ := by
        intro F hF0 hF64 hAlo hAhi
        have hfrac : ∀ G : Std.I128, G.val = F.val >>> 32 →
            G.val = F.val / 2 ^ 32 := by
          intro G hG
          rw [hG, Int.shiftRight_eq_div_pow]
          norm_num
        have hA_bound : |(msb.val - 64 : Int) * 2 ^ 32 + F.val / 2 ^ 32| ≤
            33 * 2 ^ 32 := by
          have h1 : (32 : Int) ≤ msb.val := by exact_mod_cast hmsb_lo
          have h2 : (msb.val : Int) ≤ 96 := by exact_mod_cast hmsb_hi
          have h3 : 0 ≤ F.val / 2 ^ 32 := Int.ediv_nonneg hF0 (by norm_num)
          have h4 : F.val / 2 ^ 32 < 2 ^ 32 := by
            rw [Int.ediv_lt_iff_lt_mul (by norm_num : (0 : Int) < 2 ^ 32)]
            nlinarith [hF64]
          rw [abs_le]
          constructor <;> nlinarith
        step*
        · -- logbp min
          rw [log2p_x32_post, hinteger, hfrac _ log2p_fraction_x32_post]
          have hconst : math.tick_math.LOG_B_2_X32.val = 59543866431248 := by
            simp [math.tick_math.LOG_B_2_X32]
          rw [hconst]
          have hmin : Std.I128.min ≤ -(33 * 2 ^ 32 * 59543866431248 : Int) := by
            simp [Std.I128.min, Std.I128.numBits]
          nlinarith [hA_bound, abs_le.mp hA_bound]
        · rw [log2p_x32_post, hinteger, hfrac _ log2p_fraction_x32_post]
          have hconst : math.tick_math.LOG_B_2_X32.val = 59543866431248 := by
            simp [math.tick_math.LOG_B_2_X32]
          rw [hconst]
          have hmax : (33 * 2 ^ 32 * 59543866431248 : Int) ≤ Std.I128.max := by
            simp [Std.I128.max, Std.I128.numBits]
          nlinarith [hA_bound, abs_le.mp hA_bound]
        · rw [logbp_x64_post, log2p_x32_post, hinteger,
            hfrac _ log2p_fraction_x32_post]
          have hconst : math.tick_math.LOG_B_2_X32.val = 59543866431248 := by
            simp [math.tick_math.LOG_B_2_X32]
          have hconst2 : math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64.val =
              184467440737095516 := by
            simp [math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
          rw [hconst, hconst2]
          have hmin : Std.I128.min ≤
              -(33 * 2 ^ 32 * 59543866431248 + 184467440737095516 : Int) := by
            simp [Std.I128.min, Std.I128.numBits]
          nlinarith [hA_bound, abs_le.mp hA_bound]
        · rw [logbp_x64_post, log2p_x32_post, hinteger,
            hfrac _ log2p_fraction_x32_post]
          have hconst : math.tick_math.LOG_B_2_X32.val = 59543866431248 := by
            simp [math.tick_math.LOG_B_2_X32]
          have hconst2 : math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64.val =
              184467440737095516 := by
            simp [math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
          rw [hconst, hconst2]
          have hmax : (33 * 2 ^ 32 * 59543866431248 : Int) ≤ Std.I128.max := by
            simp [Std.I128.max, Std.I128.numBits]
          nlinarith [hA_bound, abs_le.mp hA_bound]
        · -- main tail
          set A : Int := (msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 with hAdef
          set lo : Int := ⌊(A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) -
            184467440737095516 / 2 ^ 64⌋ with hlodef
          set hi : Int := ⌊(A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) +
            15793534762490258745 / 2 ^ 64⌋ with hhidef
          have hbounds := lo_hi_bounds hlo hhi hAlo hAhi rfl rfl
          have hlogbp : logbp_x64.val = A * 59543866431248 := by
            rw [logbp_x64_post, log2p_x32_post, hinteger,
              hfrac _ log2p_fraction_x32_post]
            have hconst : math.tick_math.LOG_B_2_X32.val = 59543866431248 := by
              simp [math.tick_math.LOG_B_2_X32]
            rw [hconst, hAdef]
          have hi5 : i5.val = lo := by
            rw [i5_post, i4_post, hlogbp]
            have hconst2 : math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64.val =
                184467440737095516 := by
              simp [math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64]
            rw [hconst2, Int.shiftRight_eq_div_pow]
            rw [eq_comm, hlodef, Int.floor_eq_iff]
            have heq : (A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) -
                184467440737095516 / 2 ^ 64 =
                (A * 59543866431248 - 184467440737095516) / 2 ^ 64 := by
              push_cast
              ring
            rw [heq]
            constructor
            · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 64)]
              push_cast
              have h : (2 : Int) ^ 64 *
                  ((A * 59543866431248 - 184467440737095516) / 2 ^ 64) +
                  (A * 59543866431248 - 184467440737095516) % 2 ^ 64 =
                  A * 59543866431248 - 184467440737095516 := by
                omega
              have hmod : 0 ≤ (A * 59543866431248 - 184467440737095516) %
                  (2 : Int) ^ 64 := by
                apply Int.emod_nonneg
                norm_num
              have hcast : (((A * 59543866431248 - 184467440737095516) /
                  2 ^ 64 : Int) : ℝ) =
                  ((A * 59543866431248 - 184467440737095516) / 2 ^ 64 : Int) := rfl
              have hR := congrArg (Int.cast (R := ℝ)) h
              have hmodR : (0 : ℝ) ≤
                  ((A * 59543866431248 - 184467440737095516) % 2 ^ 64 : Int) := by
                exact_mod_cast hmod
              push_cast at hR
              have hcomm : (((A * 59543866431248 - 184467440737095516) /
                  2 ^ 64 : Int) : ℝ) * 2 ^ 64 =
                  2 ^ 64 * (((A * 59543866431248 - 184467440737095516) /
                  2 ^ 64 : Int) : ℝ) := by ring
              rw [show (2 : Int) ^ 64 = 18446744073709551616 by norm_num] at hmodR
              norm_num at hcomm ⊢
              linarith [hR, hmodR, hcomm]
            · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 64)]
              push_cast
              have h : (2 : Int) ^ 64 *
                  ((A * 59543866431248 - 184467440737095516) / 2 ^ 64) +
                  (A * 59543866431248 - 184467440737095516) % 2 ^ 64 =
                  A * 59543866431248 - 184467440737095516 := by
                omega
              have hmod : (A * 59543866431248 - 184467440737095516) %
                  (2 : Int) ^ 64 < 2 ^ 64 := by
                apply Int.emod_lt
                norm_num
              have hR := congrArg (Int.cast (R := ℝ)) h
              have hmodR : (((A * 59543866431248 - 184467440737095516) %
                  2 ^ 64 : Int) : ℝ) < 2 ^ 64 := by
                exact_mod_cast hmod
              push_cast at hR
              have hcomm : (((A * 59543866431248 - 184467440737095516) /
                  2 ^ 64 : Int) : ℝ) * 2 ^ 64 =
                  2 ^ 64 * (((A * 59543866431248 - 184467440737095516) /
                  2 ^ 64 : Int) : ℝ) := by ring
              have hmodR2 : (((A * 59543866431248 - 184467440737095516) %
                  2 ^ 64 : Int) : ℝ) < 2 ^ 64 := hmodR
              norm_num at hmodR2 hcomm ⊢
              linarith [hR, hmodR2, hcomm]
          have hlo_range : -443637 ≤ lo ∧ lo ≤ 443636 := by
            constructor <;> omega
          apply WP.spec_bind (show
              I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i5
              ⦃ r1 => ∃ t : Std.I32, r1 = core.result.Result.Ok t ∧ t.val = lo ⦄ from by
            unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
              IScalar.tryMkOpt
            split_ifs with hb
            · simp only [WP.spec_ok]
              refine ⟨IScalar.ofIntCore i5.val
                (IScalar.check_bounds_imp_inBounds hb), rfl, ?_⟩
              exact (I32.ofInt_val_eq (by simp [IScalarTy.numBits]; omega)).trans hi5
            · exfalso
              apply hb
              simp [IScalar.check_bounds, hi5]
              omega)
          rintro r1 ⟨tick_low, hr1, htick_low⟩
          rw [hr1]
          step*
          · rw [hlogbp]
            have hconst : math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64.val =
                15793534762490258745 := by
              simp [math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
            rw [hconst]
            have hmin : Std.I128.min ≤
                -(33 * 2 ^ 32 * 59543866431248 : Int) := by
              simp [Std.I128.min, Std.I128.numBits]
            nlinarith [hA_bound, abs_le.mp hA_bound]
          · rw [hlogbp]
            have hconst : math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64.val =
                15793534762490258745 := by
              simp [math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
            rw [hconst]
            have hmax : (33 * 2 ^ 32 * 59543866431248 +
                15793534762490258745 : Int) ≤ Std.I128.max := by
              simp [Std.I128.max, Std.I128.numBits]
            nlinarith [hA_bound, abs_le.mp hA_bound]
          · -- i7 = hi, try_from, branch
            have hi7 : i7.val = hi := by
              rw [i7_post, i6_post, hlogbp]
              have hconst : math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64.val =
                  15793534762490258745 := by
                simp [math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
              rw [hconst, Int.shiftRight_eq_div_pow]
              rw [eq_comm, hhidef, Int.floor_eq_iff]
              have heq : (A : ℝ) / 2 ^ 32 * (59543866431248 / 2 ^ 32) +
                  15793534762490258745 / 2 ^ 64 =
                  (A * 59543866431248 + 15793534762490258745) / 2 ^ 64 := by
                push_cast
                ring
              rw [heq]
              constructor
              · rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 64)]
                push_cast
                have h : (2 : Int) ^ 64 *
                    ((A * 59543866431248 + 15793534762490258745) / 2 ^ 64) +
                    (A * 59543866431248 + 15793534762490258745) % 2 ^ 64 =
                    A * 59543866431248 + 15793534762490258745 := by omega
                have hmod : 0 ≤ (A * 59543866431248 + 15793534762490258745) %
                    (2 : Int) ^ 64 := Int.emod_nonneg _ (by norm_num)
                have hR := congrArg (Int.cast (R := ℝ)) h
                have hmodR : (0 : ℝ) ≤
                    ((A * 59543866431248 + 15793534762490258745) % 2 ^ 64 : Int) := by
                  exact_mod_cast hmod
                push_cast at hR
                have hcomm : (((A * 59543866431248 + 15793534762490258745) /
                    2 ^ 64 : Int) : ℝ) * 2 ^ 64 =
                    2 ^ 64 * (((A * 59543866431248 + 15793534762490258745) /
                    2 ^ 64 : Int) : ℝ) := by ring
                rw [show (2 : Int) ^ 64 = 18446744073709551616 by norm_num] at hmodR
                norm_num at hcomm ⊢
                linarith [hR, hmodR, hcomm]
              · rw [div_lt_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 64)]
                push_cast
                have h : (2 : Int) ^ 64 *
                    ((A * 59543866431248 + 15793534762490258745) / 2 ^ 64) +
                    (A * 59543866431248 + 15793534762490258745) % 2 ^ 64 =
                    A * 59543866431248 + 15793534762490258745 := by omega
                have hmod : (A * 59543866431248 + 15793534762490258745) %
                    (2 : Int) ^ 64 < 2 ^ 64 := Int.emod_lt _ (by norm_num)
                have hR := congrArg (Int.cast (R := ℝ)) h
                have hmodR : (((A * 59543866431248 + 15793534762490258745) %
                    2 ^ 64 : Int) : ℝ) < 2 ^ 64 := by exact_mod_cast hmod
                push_cast at hR
                have hcomm : (((A * 59543866431248 + 15793534762490258745) /
                    2 ^ 64 : Int) : ℝ) * 2 ^ 64 =
                    2 ^ 64 * (((A * 59543866431248 + 15793534762490258745) /
                    2 ^ 64 : Int) : ℝ) := by ring
                norm_num at hmodR hcomm ⊢
                linarith [hR, hmodR, hcomm]
            apply WP.spec_bind (show
                I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from i7
                ⦃ r2 => ∃ t : Std.I32, r2 = core.result.Result.Ok t ∧
                  t.val = hi ⦄ from by
              unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
                IScalar.tryMkOpt
              split_ifs with hb
              · simp only [WP.spec_ok]
                refine ⟨IScalar.ofIntCore i7.val
                  (IScalar.check_bounds_imp_inBounds hb), rfl, ?_⟩
                exact (I32.ofInt_val_eq (by simp [IScalarTy.numBits]; omega)).trans hi7
              · exfalso
                apply hb
                simp [IScalar.check_bounds, hi7]
                omega)
            rintro r2 ⟨tick_high, hr2, htick_high⟩
            rw [hr2]
            have _st_sqrt_wp : ∀ t : Std.I32, -443636 ≤ t.val →
                t.val ≤ 443636 →
                math.tick_math.sqrt_price_from_tick_index t ⦃ q =>
                  q.val = sval t.val ⦄ := by
              intro t h1 h2
              obtain ⟨q, hq, hqval⟩ := sqrt_char t h1 h2
              rw [hq]
              exact (WP.spec_ok q).mpr hqval
            step*
            all_goals
              first
                | omega
                | exact ⟨lo, hi, hbounds.1, hbounds.2.1, hbounds.2.2.1,
                    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2,
                    Or.inl ⟨by
                      have h : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      omega, Or.inl (by
                      have h1 : tick_low.val = lo := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_low_post; simp at hh; omega
                      have h2 : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      have h3 := congrArg Std.I32.val ‹tick_low = tick_high›
                      omega)⟩⟩
                | exact ⟨lo, hi, hbounds.1, hbounds.2.1, hbounds.2.2.1,
                    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2,
                    Or.inl ⟨by
                      have h : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      omega, Or.inr (by
                      have h2 : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      have hle : actual_tick_high_sqrt_price_x64.val ≤ p.val := by
                        exact_mod_cast ‹actual_tick_high_sqrt_price_x64 ≤ p›
                      have hsval : actual_tick_high_sqrt_price_x64.val = sval hi := by
                        rw [actual_tick_high_sqrt_price_x64_post, h2]
                      omega)⟩⟩
                | exact ⟨lo, hi, hbounds.1, hbounds.2.1, hbounds.2.2.1,
                    hbounds.2.2.2.1, hbounds.2.2.2.2.1, hbounds.2.2.2.2.2,
                    Or.inr ⟨by
                      have h : tick_low.val = lo := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_low_post; simp at hh; omega
                      omega, by
                      have h1 : tick_low.val = lo := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_low_post; simp at hh; omega
                      have h2 : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      have hne : lo ≠ hi := by
                        intro hEq
                        apply ‹¬tick_low = tick_high›
                        apply Std.IScalar.eq_of_val_eq
                        omega
                      omega, by
                      have h2 : tick_high.val = hi := by have hh := congrArg (fun r => match r with | core.result.Result.Ok t => t.val | _ => 0) tick_high_post; simp at hh; omega
                      have hgt : p.val < actual_tick_high_sqrt_price_x64.val := by
                        have h := ‹¬actual_tick_high_sqrt_price_x64 ≤ p›
                        have h2 : p < actual_tick_high_sqrt_price_x64 := not_le.mp h
                        exact_mod_cast h2
                      have hsval : actual_tick_high_sqrt_price_x64.val = sval hi := by
                        rw [actual_tick_high_sqrt_price_x64_post, h2]
                      omega⟩⟩
      by_cases hmsb : msb ≥ 64#u32
      · simp only [hmsb, if_true]
        step*
        apply WP.spec_bind (show Shared0U128.Insts.CoreOpsBitShrU32U128.shr p x
            ⦃ r => r.val = p.val / 2 ^ x.val ⦄ from by
          unfold Shared0U128.Insts.CoreOpsBitShrU32U128.shr
          step*)
        intro r hr
        have hmsb64 : 64 ≤ msb.val := by
          have h := hmsb
          simp at h
          omega
        have hr_lo : 2 ^ 63 ≤ r.val := by
          rw [hr, x_post]
          rw [Nat.le_div_iff_mul_le (by positivity)]
          calc 2 ^ 63 * 2 ^ (msb.val - 63) = 2 ^ msb.val := by
                rw [← pow_add]
                congr 1
                omega
          _ ≤ p.val := hpow_lo
        have hr_hi : r.val < 2 ^ 64 := by
          rw [hr, x_post]
          apply Nat.div_lt_of_lt_mul
          have heq : 2 ^ (msb.val + 1) = 2 ^ 64 * 2 ^ (msb.val - 63) := by
            rw [← pow_add]
            congr 1
            omega
          omega
        have hlogr : |Real.logb 2 r.val - (Real.logb 2 p.val - (msb.val - 63))| ≤
            1 / 10 ^ 12 := by
          have hbound := logb_ratio_bound
            (a := (r.val : ℝ)) (b := (p.val : ℝ) / 2 ^ (msb.val - 63))
            (d := 1 / 2 ^ 62)
            (by exact_mod_cast (by omega : 0 < r.val))
            (by positivity) (by norm_num)
            (by
              rw [hr, x_post]
              have h := Nat.cast_div_le (α := ℝ) (m := p.val)
                (n := 2 ^ (msb.val - 63))
              push_cast at h
              have hbpos : (0 : ℝ) ≤ (p.val : ℝ) / 2 ^ (msb.val - 63) := by
                positivity
              nlinarith [h, hbpos, mul_nonneg hbpos (by norm_num : (0 : ℝ) ≤ 1 / 2 ^ 62)])
            (by
              rw [hr, x_post]
              have hmod : p.val % 2 ^ (msb.val - 63) < 2 ^ (msb.val - 63) :=
                Nat.mod_lt _ (by positivity)
              have hdecomp : p.val = 2 ^ (msb.val - 63) *
                  (p.val / 2 ^ (msb.val - 63)) + p.val % 2 ^ (msb.val - 63) :=
                (Nat.div_add_mod p.val (2 ^ (msb.val - 63))).symm
              have hcast := congrArg (Nat.cast (R := ℝ)) hdecomp
              push_cast at hcast
              have hmodr : ((p.val % 2 ^ (msb.val - 63) : Nat) : ℝ)
                  < 2 ^ (msb.val - 63) := by exact_mod_cast hmod
              have hrr : (2 : ℝ) ^ 63 ≤ r.val := by exact_mod_cast hr_lo
              rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ (msb.val - 63))]
              push_cast
              rw [hr, x_post] at hrr
              nlinarith [hcast, hmodr, hrr])
          have heq : Real.logb 2 ((p.val : ℝ) / 2 ^ (msb.val - 63)) =
              Real.logb 2 p.val - (msb.val - 63) := by
            rw [Real.logb_div (by exact_mod_cast (by omega : p.val ≠ 0))
              (by positivity), Real.logb_pow]
            simp only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
            push_cast
            have hmsbR : (64 : ℝ) ≤ msb.val := by exact_mod_cast hmsb64
            rw [Nat.cast_sub (by omega : 63 ≤ msb.val)]
            push_cast
            ring
          rw [heq] at hbound
          linarith [hbound]
        apply WP.spec_bind (tick_loop_spec (Real.logb 2 r.val - 63)
          9223372036854775808#i128 0#u32 0#i128 r (by norm_num) (by norm_num)
          ⟨hr_lo, hr_hi⟩ ⟨by norm_num, by norm_num⟩ (by simp))
        intro F hF
        apply htail F hF.1 hF.2.1
        · have hFdiv_lo : (F.val : ℝ) / 2 ^ 64 - 1 / 2 ^ 32 <
              ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            have h : (2 : Int) ^ 32 * (F.val / 2 ^ 32) + F.val % 2 ^ 32 = F.val := by
              omega
            have hmod : (F.val % (2 : Int) ^ 32) < 2 ^ 32 :=
              Int.emod_lt _ (by norm_num)
            have hR := congrArg (Int.cast (R := ℝ)) h
            push_cast at hR
            have hmodR : ((F.val % (2 : Int) ^ 32 : Int) : ℝ) < 2 ^ 32 := by
              exact_mod_cast hmod
            norm_num at hR hmodR ⊢
            linarith [hR, hmodR]
          have htheta := hF.2.2
          rw [abs_le] at hlogr
          have hAeq : (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) /
              2 ^ 32 = (msb.val - 64) + ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            push_cast
            ring
          rw [hAeq]
          have hmsbR : (64 : ℝ) ≤ msb.val := by exact_mod_cast hmsb64
          linarith [htheta.1, htheta.2, hlogr.1, hlogr.2, hFdiv_lo, hmsbR]
        · have hFdiv_hi : ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 ≤
              (F.val : ℝ) / 2 ^ 64 := by
            have h : (2 : Int) ^ 32 * (F.val / 2 ^ 32) + F.val % 2 ^ 32 = F.val := by
              omega
            have hmod : 0 ≤ F.val % (2 : Int) ^ 32 :=
              Int.emod_nonneg _ (by norm_num)
            have hR := congrArg (Int.cast (R := ℝ)) h
            push_cast at hR
            have hmodR : (0 : ℝ) ≤ ((F.val % (2 : Int) ^ 32 : Int) : ℝ) := by
              exact_mod_cast hmod
            norm_num at hR ⊢
            rw [show (2 : Int) ^ 32 = 4294967296 by norm_num] at hmodR
            linarith [hR, hmodR]
          have htheta := hF.2.2
          rw [abs_le] at hlogr
          have hAeq : (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) /
              2 ^ 32 = (msb.val - 64) + ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            push_cast
            ring
          rw [hAeq]
          have hmsbR : (64 : ℝ) ≤ msb.val := by exact_mod_cast hmsb64
          linarith [htheta.1, htheta.2, hlogr.1, hlogr.2, hFdiv_hi, hmsbR]
      · simp only [hmsb, if_false]
        step*
        apply WP.spec_bind (show Shared0U128.Insts.CoreOpsBitShlU32U128.shl p x
            ⦃ r => r.val = p.val * 2 ^ x.val ⦄ from by
          unfold Shared0U128.Insts.CoreOpsBitShlU32U128.shl
          step*
          rw [r_post, Nat.shiftLeft_eq]
          apply Nat.mod_eq_of_lt
          have hmsb63 : msb.val ≤ 63 := by
            have h := hmsb
            simp at h
            omega
          rw [x_post]
          have hsize : Std.U128.size = 2 ^ 128 := by
            norm_num [Std.U128.size, Std.UScalar.size, Std.U128.numBits]
          rw [hsize]
          calc p.val * 2 ^ (63 - msb.val) < 2 ^ (msb.val + 1) * 2 ^ (63 - msb.val) :=
                Nat.mul_lt_mul_of_lt_of_le hpow_hi le_rfl (by positivity)
          _ = 2 ^ 64 := by
                rw [← pow_add]
                congr 1
                omega
          _ < 2 ^ 128 := by norm_num)
        intro r hr
        have hmsb63 : msb.val ≤ 63 := by
          have h := hmsb
          simp at h
          omega
        have hr_lo : 2 ^ 63 ≤ r.val := by
          rw [hr, x_post]
          calc (2 : Nat) ^ 63 = 2 ^ msb.val * 2 ^ (63 - msb.val) := by
                rw [← pow_add]
                congr 1
                omega
          _ ≤ p.val * 2 ^ (63 - msb.val) :=
                Nat.mul_le_mul_right _ hpow_lo
        have hr_hi : r.val < 2 ^ 64 := by
          rw [hr, x_post]
          calc p.val * 2 ^ (63 - msb.val) <
                2 ^ (msb.val + 1) * 2 ^ (63 - msb.val) :=
                Nat.mul_lt_mul_of_lt_of_le hpow_hi le_rfl (by positivity)
          _ = 2 ^ 64 := by
                rw [← pow_add]
                congr 1
                omega
        have hlogr : Real.logb 2 r.val = Real.logb 2 p.val + (63 - msb.val) := by
          rw [hr, x_post]
          push_cast
          rw [Real.logb_mul (by exact_mod_cast (by omega : p.val ≠ 0))
            (by positivity), Real.logb_pow]
          simp only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
          have hmsbR : (msb.val : ℝ) ≤ 63 := by exact_mod_cast hmsb63
          rw [Nat.cast_sub hmsb63]
          push_cast
          ring
        apply WP.spec_bind (tick_loop_spec (Real.logb 2 r.val - 63)
          9223372036854775808#i128 0#u32 0#i128 r (by norm_num) (by norm_num)
          ⟨hr_lo, hr_hi⟩ ⟨by norm_num, by norm_num⟩ (by simp))
        intro F hF
        apply htail F hF.1 hF.2.1
        · have hFdiv_lo : (F.val : ℝ) / 2 ^ 64 - 1 / 2 ^ 32 <
              ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            have h : (2 : Int) ^ 32 * (F.val / 2 ^ 32) + F.val % 2 ^ 32 = F.val := by
              omega
            have hmod : (F.val % (2 : Int) ^ 32) < 2 ^ 32 :=
              Int.emod_lt _ (by norm_num)
            have hR := congrArg (Int.cast (R := ℝ)) h
            push_cast at hR
            have hmodR : ((F.val % (2 : Int) ^ 32 : Int) : ℝ) < 2 ^ 32 := by
              exact_mod_cast hmod
            norm_num at hR hmodR ⊢
            linarith [hR, hmodR]
          have htheta := hF.2.2
          have hAeq : (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) /
              2 ^ 32 = (msb.val - 64) + ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            push_cast
            ring
          rw [hAeq]
          have hmsbR : (msb.val : ℝ) ≤ 63 := by exact_mod_cast hmsb63
          push_cast at hlogr
          linarith [htheta.1, htheta.2, hlogr, hFdiv_lo, hmsbR]
        · have hFdiv_hi : ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 ≤
              (F.val : ℝ) / 2 ^ 64 := by
            have h : (2 : Int) ^ 32 * (F.val / 2 ^ 32) + F.val % 2 ^ 32 = F.val := by
              omega
            have hmod : 0 ≤ F.val % (2 : Int) ^ 32 :=
              Int.emod_nonneg _ (by norm_num)
            have hR := congrArg (Int.cast (R := ℝ)) h
            push_cast at hR
            have hmodR : (0 : ℝ) ≤ ((F.val % (2 : Int) ^ 32 : Int) : ℝ) := by
              exact_mod_cast hmod
            norm_num at hR ⊢
            rw [show (2 : Int) ^ 32 = 4294967296 by norm_num] at hmodR
            linarith [hR, hmodR]
          have htheta := hF.2.2
          have hAeq : (((msb.val - 64) * 2 ^ 32 + F.val / 2 ^ 32 : Int) : ℝ) /
              2 ^ 32 = (msb.val - 64) + ((F.val / 2 ^ 32 : Int) : ℝ) / 2 ^ 32 := by
            push_cast
            ring
          rw [hAeq]
          have hmsbR : (msb.val : ℝ) ≤ 63 := by exact_mod_cast hmsb63
          push_cast at hlogr
          linarith [htheta.1, htheta.2, hlogr, hFdiv_hi, hmsbR]
  obtain ⟨ret, hret, lo, hi, h1, h2, h3, h4, h5, h6, h7⟩ :=
    B031.spec_ok_exists hwp
  exact ⟨ret, lo, hi, hret, h1, h2, h3, h4, h5, h6, h7⟩
end B032
theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val :=
  B032.final_of_chars B032.sqrt_char B032.tick_char p hlo hhi
