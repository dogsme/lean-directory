import AmmMath.TickMath

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace B036

def pairs : List (Nat × Nat) := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]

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

theorem neg_successor_of_carry {t k c : Nat} {lower higher : List (Nat × Nat)}
    (hsplit : pairs = lower ++ (k, c) :: higher)
    (hlow_lt : ∀ p ∈ lower, p.1 < k)
    (hhigh_gt : ∀ p ∈ higher, k < p.1)
    (hhigh_const : ∀ p ∈ higher, p.2 ≤ 2 ^ 64)
    (hcarry : ∀ j < k, t.testBit j = true)
    (hkbit : t.testBit k = false)
    (hlt : c < runAll (2 ^ 64) lower (2 ^ 64))
    (hdiff : (2 ^ 64) ^ higher.length * higher.length
      < (runAll (2 ^ 64) lower (2 ^ 64) - c) * (higher.map Prod.snd).prod) :
    runStep (2 ^ 64) (t + 1) pairs (2 ^ 64)
      < runStep (2 ^ 64) t pairs (2 ^ 64) := by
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


theorem successor {t : Nat} (ht : t < 443636) :
    runStep (2 ^ 64) (t + 1) pairs (2 ^ 64)
      < runStep (2 ^ 64) t pairs (2 ^ 64) := by
  cases h0 : t.testBit 0 with
  | false =>
    exact neg_successor_of_carry (lower := []) (higher := [(1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 0) (c := 18445821805675395072) rfl (by decide) (by decide) (by decide) (by intro j hj; omega) h0 (by decide) (by decide)
  | true =>
    cases h1 : t.testBit 1 with
    | false =>
      exact neg_successor_of_carry (lower := [(0, 18445821805675395072)]) (higher := [(2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 1) (c := 18444899583751176192) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 := (by omega); rcases hdisj with rfl <;> assumption) h1 (by decide) (by decide)
    | true =>
      cases h2 : t.testBit 2 with
      | false =>
        exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192)]) (higher := [(3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 2) (c := 18443055278223355904) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 := (by omega); rcases hdisj with rfl | rfl <;> assumption) h2 (by decide) (by decide)
      | true =>
        cases h3 : t.testBit 3 with
        | false =>
          exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904)]) (higher := [(4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 3) (c := 18439367220385607680) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 := (by omega); rcases hdisj with rfl | rfl | rfl <;> assumption) h3 (by decide) (by decide)
        | true =>
          cases h4 : t.testBit 4 with
          | false =>
            exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680)]) (higher := [(5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 4) (c := 18431993317065453568) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl <;> assumption) h4 (by decide) (by decide)
          | true =>
            cases h5 : t.testBit 5 with
            | false =>
              exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568)]) (higher := [(6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 5) (c := 18417254355718170624) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl <;> assumption) h5 (by decide) (by decide)
            | true =>
              cases h6 : t.testBit 6 with
              | false =>
                exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624)]) (higher := [(7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 6) (c := 18387811781193609216) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h6 (by decide) (by decide)
              | true =>
                cases h7 : t.testBit 7 with
                | false =>
                  exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216)]) (higher := [(8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 7) (c := 18329067761203558400) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h7 (by decide) (by decide)
                | true =>
                  cases h8 : t.testBit 8 with
                  | false =>
                    exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400)]) (higher := [(9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 8) (c := 18212142134806163456) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h8 (by decide) (by decide)
                  | true =>
                    cases h9 : t.testBit 9 with
                    | false =>
                      exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456)]) (higher := [(10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 9) (c := 17980523815641700352) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h9 (by decide) (by decide)
                    | true =>
                      cases h10 : t.testBit 10 with
                      | false =>
                        exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352)]) (higher := [(11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 10) (c := 17526086738831433728) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h10 (by decide) (by decide)
                      | true =>
                        cases h11 : t.testBit 11 with
                        | false =>
                          exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728)]) (higher := [(12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 11) (c := 16651378430235570176) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h11 (by decide) (by decide)
                        | true =>
                          cases h12 : t.testBit 12 with
                          | false =>
                            exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176)]) (higher := [(13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 12) (c := 15030750278694412288) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h12 (by decide) (by decide)
                          | true =>
                            cases h13 : t.testBit 13 with
                            | false =>
                              exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288)]) (higher := [(14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 13) (c := 12247334978884435968) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h13 (by decide) (by decide)
                            | true =>
                              cases h14 : t.testBit 14 with
                              | false =>
                                exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968)]) (higher := [(15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 14) (c := 8131365268886854656) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h14 (by decide) (by decide)
                              | true =>
                                cases h15 : t.testBit 15 with
                                | false =>
                                  exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656)]) (higher := [(16, 696457651848324352), (17, 26294789957507116), (18, 37481735321082)]) (k := 15) (c := 3584323654725218816) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h15 (by decide) (by decide)
                                | true =>
                                  cases h16 : t.testBit 16 with
                                  | false =>
                                    exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816)]) (higher := [(17, 26294789957507116), (18, 37481735321082)]) (k := 16) (c := 696457651848324352) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h16 (by decide) (by decide)
                                  | true =>
                                    cases h17 : t.testBit 17 with
                                    | false =>
                                      exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352)]) (higher := [(18, 37481735321082)]) (k := 17) (c := 26294789957507116) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h17 (by decide) (by decide)
                                    | true =>
                                      cases h18 : t.testBit 18 with
                                      | false =>
                                        exact neg_successor_of_carry (lower := [(0, 18445821805675395072), (1, 18444899583751176192), (2, 18443055278223355904), (3, 18439367220385607680), (4, 18431993317065453568), (5, 18417254355718170624), (6, 18387811781193609216), (7, 18329067761203558400), (8, 18212142134806163456), (9, 17980523815641700352), (10, 17526086738831433728), (11, 16651378430235570176), (12, 15030750278694412288), (13, 12247334978884435968), (14, 8131365268886854656), (15, 3584323654725218816), (16, 696457651848324352), (17, 26294789957507116)]) (higher := []) (k := 18) (c := 37481735321082) rfl (by decide) (by decide) (by decide) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption) h18 (by decide) (by decide)
                                      | true =>
                                        have hge := le_of_all_testBits (t := t) (n := 19) (by intro j hj; have hdisj : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 ∨ j = 15 ∨ j = 16 ∨ j = 17 ∨ j = 18 := (by omega); rcases hdisj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
                                        omega

theorem antimono {s t : Nat} (hs : s ≤ t) (ht : t ≤ 443636) :
    runStep (2 ^ 64) t pairs (2 ^ 64) ≤ runStep (2 ^ 64) s pairs (2 ^ 64) :=
  ge_of_successor (F := fun u => runStep (2 ^ 64) u pairs (2 ^ 64)) (fun u hu => by have := successor (t := u) hu; omega) hs ht

theorem strict {s t : Nat} (hst : s < t) (ht : t ≤ 443636) :
    runStep (2 ^ 64) t pairs (2 ^ 64) < runStep (2 ^ 64) s pairs (2 ^ 64) := by
  have hsucc := successor (show s < 443636 by omega)
  have hanti := antimono (show s + 1 ≤ t by omega) ht
  omega

theorem applyBits_eq (a : Nat) (l : List (Nat × Nat)) (r : Nat) :
    AmmMath.TickMath.applyBits a l r = runStep AmmMath.TickMath.Q64 a l r := by
  induction l generalizing r with
  | nil => rfl
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    simp only [AmmMath.TickMath.applyBits, runStep, AmmMath.TickMath.mulShift]
    exact ih _

theorem ratio_eq (a : Nat) :
    AmmMath.TickMath.ratioAtAbsTick a = runStep (2 ^ 64) a pairs (2 ^ 64) := by
  have hstep : runStep (2 ^ 64) a pairs (2 ^ 64)
      = runStep (2 ^ 64) a AmmMath.TickMath.FACTORS
          (if a.testBit 0 then AmmMath.TickMath.BIT0_FACTOR else 2 ^ 64) := by
    show runStep (2 ^ 64) a ((0, 18445821805675395072) :: AmmMath.TickMath.FACTORS) (2 ^ 64) = _
    rw [runStep]
    by_cases h0 : a.testBit 0
    · rw [ite_eq_left h0, ite_eq_left h0, Nat.mul_div_cancel_left _ (Nat.two_pow_pos 64)]
      rfl
    · rw [ite_eq_right h0, ite_eq_right h0]
  rw [hstep]
  unfold AmmMath.TickMath.ratioAtAbsTick
  rw [applyBits_eq]
  rfl

end B036

open AmmMath.TickMath in
theorem AmmMath.TickMath.sqrtPriceAtTick_strictMono (t t' : Int)
    (hlo : MIN_TICK ≤ t) (hlt : t < t') (hhi : t' ≤ MAX_TICK) :
    sqrtPriceAtTick t < sqrtPriceAtTick t' := by
  have hbound : ∀ u : Int, MIN_TICK ≤ u → u ≤ MAX_TICK → u.natAbs ≤ 443636 := by
    intro u h1 h2
    have hMIN : MIN_TICK = -443636 := rfl
    have hMAX : MAX_TICK = 443636 := rfl
    omega
  have htbound := hbound t hlo (by have hMAX : MAX_TICK = 443636 := rfl; omega)
  have ht'bound := hbound t' (by have hMIN : MIN_TICK = -443636 := rfl; omega) hhi
  have hratio_strict : ∀ {s u : Nat}, s < u → u ≤ 443636 →
      ratioAtAbsTick u < ratioAtAbsTick s := by
    intro s u hsu hu
    rw [B036.ratio_eq, B036.ratio_eq]
    exact B036.strict hsu hu
  have hratio_pos : ∀ u : Int, 0 < ratioAtAbsTick u.natAbs :=
    fun u => (sqrt_price_at_tick_well_defined u).1
  have hratio_le : ∀ u : Int, ratioAtAbsTick u.natAbs ≤ Q64 :=
    fun u => (sqrt_price_at_tick_well_defined u).2.1
  by_cases ht'pos : 0 < t'
  · by_cases htpos : 0 < t
    · -- both positive: ratio strictly decreases, inversion strictly increases
      have habs : t.natAbs < t'.natAbs := by omega
      have hrat : ratioAtAbsTick t'.natAbs < ratioAtAbsTick t.natAbs :=
        hratio_strict habs ht'bound
      unfold sqrtPriceAtTick
      rw [ite_eq_left htpos, ite_eq_left ht'pos]
      -- x := ratio t' < y := ratio t ≤ Q64, show U128_MAX / y < U128_MAX / x
      have hxpos0 : 0 < ratioAtAbsTick t'.natAbs := hratio_pos t'
      have hyle0 : ratioAtAbsTick t.natAbs ≤ Q64 := hratio_le t
      generalize hx : ratioAtAbsTick t'.natAbs = x
      generalize hy : ratioAtAbsTick t.natAbs = y
      rw [hx] at hxpos0 hrat
      rw [hy] at hyle0 hrat
      have hxpos : 0 < x := hxpos0
      have hyle : y ≤ Q64 := hyle0
      by_cases hgoal : U128_MAX / y < U128_MAX / x
      · exact hgoal
      · exfalso
        have hcon : U128_MAX / x ≤ U128_MAX / y := Nat.le_of_not_lt hgoal
        have hypos : 0 < y := by omega
        have hA : U128_MAX < (U128_MAX / y + 1) * x := by
          have h := Nat.div_add_mod U128_MAX x
          have hm := Nat.mod_lt U128_MAX hxpos
          have hle : x * (U128_MAX / x) ≤ x * (U128_MAX / y) :=
            Nat.mul_le_mul_left x hcon
          have hexp : (U128_MAX / y + 1) * x = x * (U128_MAX / y) + x := by
            rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (U128_MAX / y) x]
          omega
        have hB : (U128_MAX / y) * y ≤ U128_MAX := Nat.div_mul_le_self _ _
        have hmul : (U128_MAX / y) * (y - x) < x := by
          have hexp1 : (U128_MAX / y) * y
              = (U128_MAX / y) * x + (U128_MAX / y) * (y - x) := by
            rw [← Nat.mul_add]; congr 1; omega
          have hexp2 : (U128_MAX / y + 1) * x = (U128_MAX / y) * x + x := by
            rw [Nat.add_mul, Nat.one_mul]
          omega
        have hqge : Q64 - 1 ≤ U128_MAX / y := by
          rw [Nat.le_div_iff_mul_le hypos]
          have h1 : (Q64 - 1) * y ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ hyle
          have hnum : (2 ^ 64 - 1) * 2 ^ 64 ≤ 2 ^ 128 - 1 := by decide
          unfold Q64 at h1 ⊢
          unfold U128_MAX
          omega
        have hge : Q64 - 1 ≤ (U128_MAX / y) * (y - x) := by
          calc Q64 - 1 ≤ U128_MAX / y := hqge
            _ = (U128_MAX / y) * 1 := (Nat.mul_one _).symm
            _ ≤ (U128_MAX / y) * (y - x) := Nat.mul_le_mul_left _ (by omega)
        unfold Q64 at hyle hge
        omega
    · -- t ≤ 0 < t': price t ≤ Q64 < price t'
      have hrat : ratioAtAbsTick t'.natAbs < Q64 := by
        have h1 : ratioAtAbsTick t'.natAbs < ratioAtAbsTick 0 :=
          hratio_strict (by omega) ht'bound
        have h0 : ratioAtAbsTick 0 = Q64 := rfl
        omega
      have hprice : Q64 < U128_MAX / ratioAtAbsTick t'.natAbs := by
        rw [Nat.lt_div_iff_mul_lt (hratio_pos t')]
        have h1 : (Q64 + 1) * ratioAtAbsTick t'.natAbs ≤ (Q64 + 1) * (Q64 - 1) :=
          Nat.mul_le_mul_left _ (by omega)
        have hnum : (2 ^ 64 + 1) * (2 ^ 64 - 1) ≤ 2 ^ 128 - 1 := by decide
        unfold Q64 at h1 ⊢
        unfold U128_MAX
        omega
      unfold sqrtPriceAtTick
      rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_left ht'pos]
      have := hratio_le t
      omega
  · -- t < t' ≤ 0: |t'| < |t|, ratio larger at t'
    have habs : t'.natAbs < t.natAbs := by omega
    have hrat : ratioAtAbsTick t.natAbs < ratioAtAbsTick t'.natAbs :=
      hratio_strict habs htbound
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega : ¬ 0 < t), ite_eq_right (by omega : ¬ 0 < t')]
    exact hrat
