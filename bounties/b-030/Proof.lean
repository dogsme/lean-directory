import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math
set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
namespace B030
abbrev U256 := math.u256_math.U256Muldiv

def B : Nat := 2 ^ 64

def V (x : U256) : Nat :=
  x.items.val.foldr (fun (w : Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0

def W (x : U256) (i : Nat) : Nat := (x.items[i]!).val

-- Abstract Nat lemmas for Knuth D digit, tested with core Lean only.

theorem qhat_le_of_pass {B vt vt2 P S V q qhat rhat s2 d0 slow : Nat}
    (hB : 2 ≤ B) (hvt : 1 ≤ vt) (hvtB : vt < B) (hvt2 : vt2 < B) (hs2 : s2 < B)
    (hP : 0 < P)
    (hVlo : P * (vt * B + vt2) ≤ V)
    (hVhi : V < P * (vt * B + vt2 + 1))
    (hS : S = P * (d0 * B + s2) + slow) (hslow : slow < P)
    (hd0 : d0 = qhat * vt + rhat)
    (hqV : q * V ≤ S) (hSlt : S < (q + 1) * V) (hV : 0 < V)
    (hqhatB : qhat < B)
    (hpass : qhat * vt2 ≤ rhat * B + s2) :
    qhat ≤ q + 1 := by
  rcases Nat.lt_or_ge qhat (q + 2) with h | h
  · omega
  exfalso
  obtain ⟨t, ht⟩ : ∃ t, qhat = t + 2 ∧ q ≤ t := ⟨qhat - 2, by omega, by omega⟩
  -- (t+1) * V > S since t+1 ≥ q+1
  have h1 : S < (t + 1) * V := by
    have : (q + 1) * V ≤ (t + 1) * V := Nat.mul_le_mul_right V (by omega)
    omega
  have h2 : (t + 1) * V < (t + 1) * (P * (vt * B + vt2 + 1)) :=
    (Nat.mul_lt_mul_left (by omega : 0 < t + 1)).mpr hVhi
  have h3 : P * (d0 * B + s2) < P * ((t + 1) * (vt * B + vt2 + 1)) := by
    have e1 : (t + 1) * (P * (vt * B + vt2 + 1)) = P * ((t + 1) * (vt * B + vt2 + 1)) := by grind
    omega
  have h4 : d0 * B + s2 < (t + 1) * (vt * B + vt2 + 1) :=
    Nat.lt_of_mul_lt_mul_left h3
  have e2 : (t + 1) * (vt * B + vt2 + 1) = (t + 1) * (vt * B) + (t + 1) * vt2 + (t + 1) := by grind
  have e3 : d0 * B = (t + 1) * (vt * B) + vt * B + rhat * B := by
    rw [hd0, ht.1]; grind
  have e4 : qhat * vt2 = (t + 1) * vt2 + vt2 := by rw [ht.1]; grind
  have hvtB' : B ≤ vt * B := by
    calc B = 1 * B := by grind
    _ ≤ vt * B := Nat.mul_le_mul_right B hvt
  omega

theorem qhat_le_of_rhat {B vt vt2 P S V q qhat rhat s2 d0 slow : Nat}
    (hB : 2 ≤ B) (hvt : 1 ≤ vt) (hvtB : vt < B) (hvt2 : vt2 < B) (hs2 : s2 < B)
    (hP : 0 < P)
    (hVlo : P * (vt * B + vt2) ≤ V)
    (hVhi : V < P * (vt * B + vt2 + 1))
    (hS : S = P * (d0 * B + s2) + slow) (hslow : slow < P)
    (hd0 : d0 = qhat * vt + rhat)
    (hqV : q * V ≤ S) (hSlt : S < (q + 1) * V) (hV : 0 < V)
    (hqhatB : qhat ≤ B)
    (hrhat : B ≤ rhat) :
    qhat ≤ q + 1 := by
  rcases Nat.lt_or_ge qhat (q + 2) with h | h
  · omega
  exfalso
  obtain ⟨t, ht⟩ : ∃ t, qhat = t + 2 ∧ q ≤ t := ⟨qhat - 2, by omega, by omega⟩
  have h1 : S < (t + 1) * V := by
    have : (q + 1) * V ≤ (t + 1) * V := Nat.mul_le_mul_right V (by omega)
    omega
  have h2 : (t + 1) * V < (t + 1) * (P * (vt * B + vt2 + 1)) :=
    (Nat.mul_lt_mul_left (by omega : 0 < t + 1)).mpr hVhi
  have h3 : P * (d0 * B + s2) < P * ((t + 1) * (vt * B + vt2 + 1)) := by
    have e1 : (t + 1) * (P * (vt * B + vt2 + 1)) = P * ((t + 1) * (vt * B + vt2 + 1)) := by grind
    omega
  have h4 : d0 * B + s2 < (t + 1) * (vt * B + vt2 + 1) :=
    Nat.lt_of_mul_lt_mul_left h3
  have e2 : (t + 1) * (vt * B + vt2 + 1) = (t + 1) * (vt * B) + (t + 1) * vt2 + (t + 1) := by grind
  have e3 : d0 * B = (t + 1) * (vt * B) + vt * B + rhat * B := by
    rw [hd0, ht.1]; grind
  have hvtB' : B ≤ vt * B := by
    calc B = 1 * B := by grind
    _ ≤ vt * B := Nat.mul_le_mul_right B hvt
  have hrB : B * B ≤ rhat * B := Nat.mul_le_mul_right B hrhat
  have hprod : (t + 1) * vt2 ≤ (B - 1) * (B - 1) := by
    apply Nat.mul_le_mul <;> omega
  have e5 : (B - 1) * (B - 1) + 2 * B = B * B + 1 := by
    cases B with
    | zero => omega
    | succ n => simp [Nat.succ_mul, Nat.mul_succ]; omega
  omega

theorem q_le_qhat0 {B vt vt2 P S V q s2 d0 slow : Nat}
    (hB : 2 ≤ B) (hvt : 0 < vt) (hvt2 : vt2 < B) (hs2 : s2 < B)
    (hP : 0 < P)
    (hVlo : P * (vt * B + vt2) ≤ V)
    (hS : S = P * (d0 * B + s2) + slow) (hslow : slow < P)
    (hqV : q * V ≤ S) :
    q ≤ d0 / vt := by
  have h1 : q * (P * (vt * B)) ≤ S := by
    have a : P * (vt * B) ≤ V := by
      have : P * (vt * B) ≤ P * (vt * B + vt2) := Nat.mul_le_mul_left P (by omega)
      omega
    calc q * (P * (vt * B)) ≤ q * V := Nat.mul_le_mul_left q a
    _ ≤ S := hqV
  have h2 : S < P * B * (d0 + 1) := by
    have a : P * (d0 * B + s2) + slow < P * (d0 * B + s2) + P := by omega
    have b : P * (d0 * B + s2) + P ≤ P * B * (d0 + 1) := by
      have c : d0 * B + s2 + 1 ≤ B * (d0 + 1) := by
        have e : B * (d0 + 1) = d0 * B + B := by grind
        omega
      calc P * (d0 * B + s2) + P = P * (d0 * B + s2 + 1) := by grind
      _ ≤ P * (B * (d0 + 1)) := Nat.mul_le_mul_left P c
      _ = P * B * (d0 + 1) := by grind
    omega
  have h3 : q * vt < d0 + 1 := by
    rcases Nat.lt_or_ge (q * vt) (d0 + 1) with hc | hc
    · exact hc
    exfalso
    have a : (d0 + 1) * (P * B) ≤ (q * vt) * (P * B) := Nat.mul_le_mul_right (P * B) hc
    have e1 : q * (P * (vt * B)) = (q * vt) * (P * B) := by grind
    have e2 : P * B * (d0 + 1) = (d0 + 1) * (P * B) := by grind
    omega
  rw [Nat.le_div_iff_mul_le hvt]
  omega

theorem qhat_gt_of_fail {B vt vt2 P S V q qhat rhat s2 d0 slow : Nat}
    (hB : 2 ≤ B) (hvt : 0 < vt) (hP : 0 < P)
    (hVlo : P * (vt * B + vt2) ≤ V)
    (hS : S = P * (d0 * B + s2) + slow) (hslow : slow < P)
    (hd0 : d0 = qhat * vt + rhat)
    (hqV : q * V ≤ S) (hSlt : S < (q + 1) * V) (hV : 0 < V)
    (hfail : rhat * B + s2 < qhat * vt2) :
    q < qhat := by
  -- show S < qhat * V, then q < qhat since otherwise qhat ≤ q gives qhat*V ≤ q*V ≤ S
  have hSV : S < qhat * V := by
    have a : qhat * (P * (vt * B + vt2)) ≤ qhat * V := Nat.mul_le_mul_left qhat hVlo
    have e1 : qhat * (P * (vt * B + vt2)) = P * (qhat * vt * B + qhat * vt2) := by
      rw [Nat.mul_left_comm, Nat.left_distrib, ← Nat.mul_assoc, Nat.mul_add]
    have hd : d0 * B = qhat * vt * B + rhat * B := by rw [hd0, Nat.add_mul]
    have b : P * (d0 * B + s2) + P ≤ P * (qhat * vt * B + qhat * vt2) := by
      have c : d0 * B + s2 + 1 ≤ qhat * vt * B + qhat * vt2 := by omega
      calc P * (d0 * B + s2) + P = P * (d0 * B + s2 + 1) := by grind
      _ ≤ P * (qhat * vt * B + qhat * vt2) := Nat.mul_le_mul_left P c
    omega
  rcases Nat.lt_or_ge q qhat with hc | hc
  · exact hc
  exfalso
  have : qhat * V ≤ q * V := Nat.mul_le_mul_right V hc
  omega
theorem qhat0_le {B vt d0 : Nat} (hB : 2 ≤ B) (hvt : B ≤ 2 * vt) (hvtB : vt < B)
    (hd0 : d0 ≤ vt * B + (B - 1)) : d0 / vt ≤ B + 1 := by
  have hvtpos : 0 < vt := by omega
  rw [Nat.div_le_iff_le_mul_add_pred hvtpos]
  -- goal: d0 ≤ (B+1)*vt + (vt-1)  (check form)
  have e2 : vt * (B + 1) = vt * B + vt := by rw [Nat.mul_add, Nat.mul_one]
  omega

theorem addback_word {B word v K t tlo Knext : Nat}
    (hB : 4 ≤ B) (hw : word < B) (hv : v < B) (hK : K ≤ 1)
    (ht : t = (word + v + K) % (B * B)) (htlo : tlo = t % B) (hKnext : Knext = t / B) :
    word + v + K = tlo + B * Knext ∧ Knext ≤ 1 ∧ t = word + v + K := by
  have hBB : 2 * B + 1 ≤ B * B := by
    have h1 : B * 4 ≤ B * B := Nat.mul_le_mul_left B (by omega)
    have h3 : B * 4 = 4 * B := by grind
    have h2 : 2 * B = B * 2 := by grind
    omega
  have ht' : t = word + v + K := by
    rw [ht]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨?_, ?_, ht'⟩
  · rw [htlo, hKnext, ht']
    exact (Nat.mod_add_div (word + v + K) B).symm
  · rw [hKnext, ht']
    have hlt : (word + v + K) / B < 2 := by
      rw [Nat.div_lt_iff_lt_mul (by omega : 0 < B)]
      have e : 2 * B = B + B := by grind
      omega
    omega
theorem mulsub_word {B qhat v word K p plo phi t tlo thi Knext : Nat}
    (hB : 4 ≤ B) (hq : qhat < B) (hv : v < B) (hw : word < B) (hK : K < B)
    (hp_eq : p = qhat * v) (hplo_eq : plo = p % B) (hphi_eq : phi = p / B)
    (ht_eq : t = ((word + (B * B - K)) % (B * B) + (B * B - plo)) % (B * B))
    (htlo_eq : tlo = t % B) (hthi_eq : thi = t / B)
    (hKnext_eq : Knext = (phi + (B - thi)) % B) :
    (word : Int) - K - p = tlo - B * Knext ∧ Knext < B := by
  have hplo : plo < B := by rw [hplo_eq]; exact Nat.mod_lt _ (by omega)
  have hp : p = plo + B * phi := by
    rw [hplo_eq, hphi_eq]; exact (Nat.mod_add_div p B).symm
  have hphi : phi ≤ B - 2 := by
    have h1 : p ≤ (B - 1) * (B - 1) := by
      rw [hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2 : (B - 1) * (B - 1) < B * (B - 1) := by
      have e : B * (B - 1) = (B - 1) * (B - 1) + (B - 1) := by
        cases B with
        | zero => omega
        | succ n => simp [Nat.succ_mul, Nat.mul_succ]
      omega
    rcases Nat.lt_or_ge phi (B - 1) with h | h
    · omega
    exfalso
    have h3 : B * (B - 1) ≤ B * phi := Nat.mul_le_mul_left B h
    omega
  have hBB : B ≤ B * B := by
    calc B = B * 1 := by grind
    _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
  have h2BB : 2 * B ≤ B * B := by
    calc 2 * B = B * 2 := by grind
    _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
  have ht : t = if K + plo ≤ word then word - K - plo
      else word + B * B - K - plo := by
    rw [ht_eq]
    by_cases hc : K + plo ≤ word
    · rw [if_pos hc]
      have e1 : (word + (B * B - K)) % (B * B) = word - K := by
        have e : word + (B * B - K) = (word - K) + B * B := by omega
        rw [e, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by omega)
      rw [e1]
      have e2 : word - K + (B * B - plo) = (word - K - plo) + B * B := by omega
      rw [e2, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [if_neg hc]
      by_cases hKw : K ≤ word
      · have e1 : (word + (B * B - K)) % (B * B) = word - K := by
          have e : word + (B * B - K) = (word - K) + B * B := by omega
          rw [e, Nat.add_mod_right]
          exact Nat.mod_eq_of_lt (by omega)
        rw [e1]
        have e2 : word - K + (B * B - plo) = word + B * B - K - plo := by omega
        rw [e2]
        apply Nat.mod_eq_of_lt; omega
      · have e1 : (word + (B * B - K)) % (B * B) = word + B * B - K := by
          have e : word + (B * B - K) = word + B * B - K := by omega
          rw [e]; apply Nat.mod_eq_of_lt; omega
        rw [e1]
        have e2 : word + B * B - K + (B * B - plo)
            = (word + B * B - K - plo) + B * B := by omega
        rw [e2, Nat.add_mod_right]
        apply Nat.mod_eq_of_lt; omega
  by_cases hc : K + plo ≤ word
  · have ht' : t = word - K - plo := by rw [ht, if_pos hc]
    have htlo : tlo = word - K - plo := by
      rw [htlo_eq, ht']; exact Nat.mod_eq_of_lt (by omega)
    have hthi : thi = 0 := by
      rw [hthi_eq, ht']; exact Nat.div_eq_of_lt (by omega)
    have hKnext : Knext = phi := by
      rw [hKnext_eq, hthi]
      have e : phi + (B - 0) = phi + B := by omega
      rw [e, Nat.add_mod_right]
      exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rw [htlo, hKnext]; omega
    · rw [hKnext]; omega
  · by_cases hc2 : K + plo ≤ word + B
    · have ht' : t = word + B * B - K - plo := by rw [ht, if_neg hc]
      have e_t : t = (B - 1) * B + (word + B - K - plo) := by
        rw [ht']
        have e : (B - 1) * B = B * B - B := by
          cases B with
          | zero => omega
          | succ n => simp [Nat.succ_mul, Nat.mul_succ]
        omega
      have htlo : tlo = word + B - K - plo := by
        rw [htlo_eq, e_t, Nat.add_comm ((B - 1) * B) _, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hthi : thi = B - 1 := by
        rw [hthi_eq, e_t, Nat.add_comm ((B - 1) * B) _,
          Nat.add_mul_div_right _ _ (by omega : 0 < B)]
        have : (word + B - K - plo) / B = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hKnext : Knext = phi + 1 := by
        rw [hKnext_eq, hthi]
        have e : phi + (B - (B - 1)) = phi + 1 := by omega
        rw [e]; exact Nat.mod_eq_of_lt (by omega)
      constructor
      · rw [htlo, hKnext]
        have e : B * (phi + 1) = B * phi + B := by grind
        omega
      · rw [hKnext]; omega
    · have hphi3 : phi ≤ B - 3 := by
        rcases Nat.lt_or_ge phi (B - 2) with h | h
        · omega
        exfalso
        have hphi_eq2 : phi = B - 2 := by omega
        have hp_ge : B * (B - 2) ≤ p := by
          have hle : B * phi ≤ p := by omega
          rw [hphi_eq2] at hle; exact hle
        have hq_eq : qhat = B - 1 := by
          rcases Nat.lt_or_ge qhat (B - 1) with h1 | h1
          · exfalso
            have h2 : p ≤ (B - 2) * (B - 1) := by
              rw [hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
            have e : B * (B - 2) = (B - 2) * (B - 1) + (B - 2) := by
              cases B with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ m => simp [Nat.succ_mul, Nat.mul_succ]
            omega
          · omega
        have hv_eq : v = B - 1 := by
          rcases Nat.lt_or_ge v (B - 1) with h1 | h1
          · exfalso
            have h2 : p ≤ (B - 1) * (B - 2) := by
              rw [hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
            have e : B * (B - 2) = (B - 1) * (B - 2) + (B - 2) := by
              cases B with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ m => simp [Nat.succ_mul, Nat.mul_succ]
            omega
          · omega
        have hplo1 : plo = 1 := by
          have e : p = (B - 2) * B + 1 := by
            rw [hp_eq, hq_eq, hv_eq]
            cases B with
            | zero => omega
            | succ n =>
              cases n with
              | zero => omega
              | succ m => simp [Nat.succ_mul, Nat.mul_succ]; grind
          rw [hplo_eq, e, Nat.add_comm ((B - 2) * B) 1, Nat.add_mul_mod_self_right]
          exact Nat.mod_eq_of_lt (by omega)
        omega
      have ht' : t = word + B * B - K - plo := by rw [ht, if_neg hc]
      have e_t : t = (B - 2) * B + (word + 2 * B - K - plo) := by
        rw [ht']
        have e : (B - 2) * B = B * B - 2 * B := by
          cases B with
          | zero => omega
          | succ n =>
            cases n with
            | zero => omega
            | succ m => simp [Nat.succ_mul, Nat.mul_succ]; grind
        have h2BB : 2 * B ≤ B * B := by
          calc 2 * B = B * 2 := by grind
          _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
        omega
      have htlo : tlo = word + 2 * B - K - plo := by
        rw [htlo_eq, e_t, Nat.add_comm ((B - 2) * B) _, Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt (by omega)
      have hthi : thi = B - 2 := by
        rw [hthi_eq, e_t, Nat.add_comm ((B - 2) * B) _,
          Nat.add_mul_div_right _ _ (by omega : 0 < B)]
        have : (word + 2 * B - K - plo) / B = 0 := Nat.div_eq_of_lt (by omega)
        omega
      have hKnext : Knext = phi + 2 := by
        rw [hKnext_eq, hthi]
        have e : phi + (B - (B - 2)) = phi + 2 := by omega
        rw [e]; exact Nat.mod_eq_of_lt (by omega)
      constructor
      · rw [htlo, hKnext]
        have e : B * (phi + 2) = B * phi + 2 * B := by grind
        omega
      · rw [hKnext]; omega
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
  have h := (x.items[i]!).hBounds
  simp [W, B] at h ⊢
  exact h

theorem bind_ok_inv {α β : Type} {m : Result α} {f : α → Result β} {y : β}
    (h : m >>= f = Result.ok y) :
    ∃ x, m = Result.ok x ∧ f x = Result.ok y := by
  cases m with
  | ret x => exact ⟨x, rfl, by simpa using h⟩
  | vis e k => simp [Std.bind] at h
  | div => simp [Std.bind] at h

theorem spec_to_ok {α : Type} {m : Result α} {p : α → Prop} {x : α}
    (hspec : m ⦃ y => p y ⦄) (h : m = Result.ok x) : p x := by
  rw [h] at hspec
  simpa using hspec

theorem ok_inj {α : Type} {a b : α}
    (h : Result.ok a = Result.ok b) : a = b := by
  have h2 := congrArg Result.match h
  simp only [Result.match.ok] at h2
  injection h2 with h3

theorem copy_spec (x : U256) :
    math.u256_math.U256Muldiv.copy x ⦃ y => y = x ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  step*
  rw [to_slice_mut_back_post, s2_post, s1_post]
  cases x
  simp [Std.Array.from_slice, Std.Array.to_slice]

theorem get_word_spec (x : U256) (i : Std.Usize) (hi : i.val < 4) :
    math.u256_math.U256Muldiv.get_word x i ⦃ r => r.val = W x i.val ⦄ := by
  unfold math.u256_math.U256Muldiv.get_word W
  have _st_copy_spec := @copy_spec
  step*
  simp_all [items_length]

theorem get_word_u128_spec (x : U256) (i : Std.Usize) (hi : i.val < 4) :
    math.u256_math.U256Muldiv.get_word_u128 x i ⦃ r => r.val = W x i.val ⦄ := by
  unfold math.u256_math.U256Muldiv.get_word_u128 W
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  step*
  simp_all [items_length]

theorem update_word_spec (x : U256) (i : Std.Usize) (hi : i.val < 4) (y : Std.U64) :
    math.u256_math.U256Muldiv.update_word x i y ⦃ z =>
      W z i.val = y.val ∧
      (∀ j, j ≠ i.val → W z j = W x j) ∧
      V z + W x i.val * B ^ i.val = V x + y.val * B ^ i.val ⦄ := by
  unfold math.u256_math.U256Muldiv.update_word
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  step*
  have hlen : x.items.length = 4 := items_length x
  have hWi : W { items := a } i.val = y.val := by
    simp [W, a_post, hlen, hi]
  have hW : ∀ j, j ≠ i.val → W { items := a } j = W x j := by
    intro j hj
    simp [W, a_post, hj]
  refine ⟨hWi, hW, ?_⟩
  rw [V_eq, V_eq]
  have hi4 : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 := by omega
  rcases hi4 with h|h|h|h <;> rw [h] at hWi <;> simp [h, hWi, hW] <;> ring

def seg (x : U256) (j i : Nat) : Nat :=
  ∑ t ∈ Finset.range i, W x (j + t) * B ^ t

theorem seg_zero (x : U256) (j : Nat) : seg x j 0 = 0 := by simp [seg]

theorem seg_succ (x : U256) (j i : Nat) :
    seg x j (i + 1) = seg x j i + W x (j + i) * B ^ i := by
  simp [seg, Finset.sum_range_succ]

theorem seg_lt (x : U256) (j i : Nat) : seg x j i < B ^ i := by
  induction i with
  | zero => rw [seg_zero]; simp only [pow_zero]; omega
  | succ i ih =>
    rw [seg_succ]
    have hW := W_lt x (j + i)
    have hB : 0 < B := by unfold B; positivity
    have h1 : W x (j + i) * B ^ i ≤ (B - 1) * B ^ i :=
      Nat.mul_le_mul_right _ (by omega)
    have h2 : (B - 1) * B ^ i + B ^ i = B ^ (i + 1) := by
      have e : (B - 1) * B ^ i + B ^ i = ((B - 1) + 1) * B ^ i := by ring
      rw [e, Nat.sub_add_cancel (by omega : 1 ≤ B), pow_succ]; ring
    omega

theorem seg_split (x : U256) (j i k : Nat) :
    seg x j (i + k) = seg x j i + B ^ i * seg x (j + i) k := by
  induction k with
  | zero => simp [seg]
  | succ k ih =>
    have e1 : i + (k + 1) = (i + k) + 1 := by omega
    rw [e1, seg_succ, ih, seg_succ]
    have e2 : j + (i + k) = (j + i) + k := by omega
    rw [e2]
    ring

theorem V_eq_seg (x : U256) : V x = seg x 0 4 := by
  rw [V_eq]
  simp [seg, Finset.sum_range_succ]
  ring

theorem V_lt (x : U256) : V x < B ^ 4 := by
  rw [V_eq_seg]
  exact seg_lt x 0 4

theorem V_mod_seg (x : U256) (i : Nat) (hi : i ≤ 4) :
    V x % B ^ i = seg x 0 i := by
  have h : V x = seg x 0 i + B ^ i * seg x i (4 - i) := by
    rw [V_eq_seg]
    have e : (4 : Nat) = i + (4 - i) := by omega
    conv_lhs => rw [e]
    rw [seg_split]
    simp
  rw [h, Nat.add_mul_mod_self_left]
  exact Nat.mod_eq_of_lt (seg_lt x 0 i)

theorem seg_congr {x y : U256} {j i : Nat}
    (h : ∀ t, t < i → W x (j + t) = W y (j + t)) :
    seg x j i = seg y j i := by
  unfold seg
  apply Finset.sum_congr rfl
  intro t ht
  simp at ht
  rw [h t ht]

theorem B_pos : 0 < B := by unfold B; positivity
theorem B_ge : 2 ≤ B := by unfold B; norm_num
theorem B_eq : B = 2 ^ 64 := rfl

theorem seg_front (x : U256) (j i : Nat) :
    seg x j (i + 1) = W x j + B * seg x (j + 1) i := by
  have h := seg_split x j 1 i
  have h1 : seg x j 1 = W x j := by simp [seg]
  rw [h1] at h
  have e : 1 + i = i + 1 := by omega
  rw [e] at h
  simpa using h

theorem seg_eq_zero {x : U256} {j i : Nat}
    (h : ∀ t, t < i → W x (j + t) = 0) : seg x j i = 0 := by
  unfold seg
  apply Finset.sum_eq_zero
  intro t ht
  simp at ht
  rw [h t ht]
  simp

theorem V_eq_seg_of_zero_above {x : U256} {m : Nat} (hm : m ≤ 4)
    (h : ∀ i, m ≤ i → i < 4 → W x i = 0) : V x = seg x 0 m := by
  rw [V_eq_seg]
  have e : (4 : Nat) = m + (4 - m) := by omega
  conv_lhs => rw [e]
  rw [seg_split]
  have hz : seg x m (4 - m) = 0 := by
    apply seg_eq_zero
    intro t ht
    apply h <;> omega
  simp [hz]

theorem V_lt_of_zero_above {x : U256} {m : Nat} (hm : m ≤ 4)
    (h : ∀ i, m ≤ i → i < 4 → W x i = 0) : V x < B ^ m := by
  rw [V_eq_seg_of_zero_above hm h]
  exact seg_lt x 0 m

theorem le_V_of_word_ne {x : U256} {m : Nat} (hm : 1 ≤ m) (hm4 : m ≤ 4)
    (h : ∀ i, m ≤ i → i < 4 → W x i = 0) (hne : W x (m - 1) ≠ 0) :
    B ^ (m - 1) ≤ V x := by
  rw [V_eq_seg_of_zero_above hm4 h]
  have hseg : seg x 0 m = seg x 0 (m - 1) + W x (m - 1) * B ^ (m - 1) := by
    have h1 := seg_succ x 0 (m - 1)
    have e : m - 1 + 1 = m := by omega
    rw [e] at h1
    simpa using h1
  rw [hseg]
  have h1 : B ^ (m - 1) ≤ W x (m - 1) * B ^ (m - 1) := by
    have h2 : 1 * B ^ (m - 1) ≤ W x (m - 1) * B ^ (m - 1) :=
      Nat.mul_le_mul_right _ (by omega)
    simpa using h2
  omega

theorem word_eq_zero_of_V_lt {x : U256} {m i : Nat} (hm : m ≤ i) (hi : i < 4)
    (hV : V x < B ^ m) : W x i = 0 := by
  by_contra hne
  have h1 : B ^ i ≤ V x := by
    have hz : ∀ j, (i + 1) ≤ j → j < 4 → W x j = 0 ∨ True := fun _ _ _ => Or.inr trivial
    -- use seg decomposition directly
    have hseg : V x = seg x 0 i + B ^ i * seg x i (4 - i) := by
      rw [V_eq_seg]
      have e : (4 : Nat) = i + (4 - i) := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      simp
    have hfront : seg x i (4 - i) = W x i + B * seg x (i + 1) (4 - i - 1) := by
      have e : 4 - i = (4 - i - 1) + 1 := by omega
      conv_lhs => rw [e]
      exact seg_front x i (4 - i - 1)
    have h2 : B ^ i * 1 ≤ B ^ i * seg x i (4 - i) := by
      apply Nat.mul_le_mul_left
      rw [hfront]
      omega
    simp at h2
    omega
  have h2 : B ^ m ≤ B ^ i := by
    apply Nat.pow_le_pow_right (by simp [B]) hm
  omega

theorem ext_words {x y : U256} (h : ∀ i, i < 4 → W x i = W y i) : x = y := by
  obtain ⟨a, b, c, d, hx⟩ := exists_words x
  obtain ⟨a', b', c', d', hy⟩ := exists_words y
  have h0 := h 0 (by norm_num)
  have h1 := h 1 (by norm_num)
  have h2 := h 2 (by norm_num)
  have h3 := h 3 (by norm_num)
  simp [W, hx, hy] at h0 h1 h2 h3
  have hval : x.items.val = y.items.val := by
    rw [hx, hy]
    simp [UScalar.eq_of_val_eq h0, UScalar.eq_of_val_eq h1,
      UScalar.eq_of_val_eq h2, UScalar.eq_of_val_eq h3]
  obtain ⟨xi⟩ := x
  obtain ⟨yi⟩ := y
  congr 1
  apply Std.Array.ext
  exact hval

theorem V_eq_zero_of_words_zero {x : U256}
    (h : ∀ i, i < 4 → W x i = 0) : V x = 0 := by
  rw [V_eq, h 0 (by norm_num), h 1 (by norm_num), h 2 (by norm_num),
    h 3 (by norm_num)]
  simp

-- Rev range iterator spec (not provided by Aeneas for this instance)
theorem W_list (x : U256) (i : Nat) (hi : i < 4) :
    W x i = (x.items.val[i]'(by rw [items_length]; exact hi)).val := by
  unfold W
  simp [items_length, hi]
theorem rev_range_next_spec
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) iter
    ⦃ r =>
      if iter.iter.start.val < iter.iter.end.val then
        ∃ i, r.1 = some i ∧ i.val + 1 = iter.iter.end.val ∧
          r.2.iter.start = iter.iter.start ∧
          r.2.iter.end.val + 1 = iter.iter.end.val
      else r.1 = none ∧ r.2 = iter ⦄ := by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  have h_lt : ∀ a b : Std.Usize,
      (core.iter.range.StepUsize).partialOrdInst.lt a b =
        ok (decide (a.val < b.val)) := by
    intro a b
    rfl
  by_cases hlt : iter.iter.start.val < iter.iter.end.val
  · simp only [hlt, if_true]
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp only [bind_ok, h_lt, hlt, decide_true, ↓reduceIte,
      core.iter.range.StepUsize, core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked,
      show (1#usize).val ≤ iter.iter.end.val from by simp; omega, ↓reduceDIte,
      bind_ok, core.cmp.impls.PartialOrdUsize.lt, hlt]
    refine (WP.spec_ok _).mpr ?_
    refine ⟨_, rfl, by simp only [UScalar.ofNatCore_val_eq]; omega, rfl,
      by simp only [UScalar.ofNatCore_val_eq]; omega⟩
  · simp only [hlt, if_false]
    unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back
    simp only [bind_ok, h_lt,
      show ¬ (iter.iter.start.val < iter.iter.end.val) from hlt,
      decide_false, Bool.false_eq_true, ↓reduceIte]
    refine (WP.spec_ok _).mpr ?_
    exact ⟨rfl, rfl⟩

theorem leading_zeros_spec (w : Std.U64) (hw : w.val ≠ 0) :
    (core.num.U64.leading_zeros w).val < 64 ∧
    2 ^ (63 - (core.num.U64.leading_zeros w).val) ≤ w.val ∧
    w.val < 2 ^ (64 - (core.num.U64.leading_zeros w).val) := by
  have hbv : w.bv ≠ 0 := by
    intro hb
    apply hw
    have h1 : w.val = w.bv.toNat := rfl
    rw [h1, hb]
    rfl
  have hlog_le : Nat.log 2 w.val ≤ 63 := by
    by_contra hc
    push_neg at hc
    have h1 : 2 ^ 64 ≤ 2 ^ Nat.log 2 w.val :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2 : 2 ^ Nat.log 2 w.val ≤ w.val :=
      Nat.pow_log_le_self 2 (by omega)
    have h3 := w.hBounds
    simp at h3
    omega
  have hval : (core.num.U64.leading_zeros w).val
      = 64 - Nat.log 2 w.val - 1 := by
    simp only [core.num.U64.leading_zeros, Aeneas.Std.BitVec.leadingZeros,
      hbv, if_false]
    have hlt : 64 - Nat.log 2 w.bv.toNat - 1 < 2 ^ 32 := by
      have e : w.bv.toNat = w.val := rfl
      omega
    have hlt2 : 64 - Nat.log 2 w.val - 1 < 2 ^ 32 := by omega
    show (64 - Nat.log 2 w.val - 1) % 2 ^ 32 = 64 - Nat.log 2 w.val - 1
    exact Nat.mod_eq_of_lt hlt2
  have hpow1 : 2 ^ Nat.log 2 w.val ≤ w.val := Nat.pow_log_le_self 2 (by omega)
  have hpow2 : w.val < 2 ^ (Nat.log 2 w.val + 1) :=
    Nat.lt_pow_succ_log_self (by norm_num) w.val
  rw [hval]
  constructor
  · omega
  constructor
  · have e : 63 - (64 - Nat.log 2 w.val - 1) = Nat.log 2 w.val := by omega
    rw [e]
    exact hpow1
  · have e : 64 - (64 - Nat.log 2 w.val - 1) = Nat.log 2 w.val + 1 := by omega
    rw [e]
    exact hpow2


theorem div_mod_eq_of_eq {a b q r : Nat} (hb : 0 < b)
    (h : a = q * b + r) (hr : r < b) : a / b = q ∧ a % b = r := by
  constructor
  · apply Nat.div_eq_of_lt_le
    · omega
    · have e : (q + 1) * b = q * b + b := by ring
      omega
  · rw [h]
    have e : q * b + r = r + q * b := by ring
    rw [e, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

theorem mul_pow_mod_eq {a s : Nat} (hs : s < 64) :
    a * 2 ^ s = (a * 2 ^ s) % B + B * (a / 2 ^ (64 - s)) := by
  have hpow : 2 ^ (64 - s) * 2 ^ s = B := by
    rw [← pow_add]
    have e : 64 - s + s = 64 := by omega
    rw [e]
    rfl
  have hdiv := Nat.div_add_mod a (2 ^ (64 - s))
  have hmod : a % 2 ^ (64 - s) < 2 ^ (64 - s) :=
    Nat.mod_lt _ (by positivity)
  have hlt : (a % 2 ^ (64 - s)) * 2 ^ s < B := by
    have h1 : (a % 2 ^ (64 - s)) * 2 ^ s < 2 ^ (64 - s) * 2 ^ s :=
      Nat.mul_lt_mul_of_lt_of_le hmod (le_refl _) (by positivity)
    omega
  have heq : a * 2 ^ s = (a % 2 ^ (64 - s)) * 2 ^ s + B * (a / 2 ^ (64 - s)) := by
    have h2 : a * 2 ^ s
        = (a / 2 ^ (64 - s) * 2 ^ (64 - s) + a % 2 ^ (64 - s)) * 2 ^ s := by
      have hd : a / 2 ^ (64 - s) * 2 ^ (64 - s) + a % 2 ^ (64 - s) = a := by
        have h3 := Nat.div_add_mod a (2 ^ (64 - s))
        have e : a / 2 ^ (64 - s) * 2 ^ (64 - s)
            = 2 ^ (64 - s) * (a / 2 ^ (64 - s)) := by ring
        omega
      rw [hd]
    rw [h2]
    have h3 : a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
        = B * (a / 2 ^ (64 - s)) := by
      calc a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
          = (a / 2 ^ (64 - s)) * (2 ^ (64 - s) * 2 ^ s) := by ring
      _ = B * (a / 2 ^ (64 - s)) := by rw [hpow]; ring
    have h4 : (a / 2 ^ (64 - s) * 2 ^ (64 - s) + a % 2 ^ (64 - s)) * 2 ^ s
        = a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
          + (a % 2 ^ (64 - s)) * 2 ^ s := by ring
    omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem V_shift_left_of_words {x y : U256} {s : Nat} (hs : s < 64)
    (hw : ∀ i, i < 4 → W y i =
      (W x i * 2 ^ s) % B + (if i = 0 ∨ s = 0 then 0
        else W x (i - 1) / 2 ^ (64 - s))) :
    V y = (V x * 2 ^ s) % B ^ 4 := by
  by_cases hs0 : s = 0
  · subst hs0
    simp at hw
    have hV : V y = V x := by
      rw [V_eq, V_eq, hw 0 (by norm_num), hw 1 (by norm_num),
        hw 2 (by norm_num), hw 3 (by norm_num)]
      simp [Nat.mod_eq_of_lt (W_lt x 0), Nat.mod_eq_of_lt (W_lt x 1),
        Nat.mod_eq_of_lt (W_lt x 2), Nat.mod_eq_of_lt (W_lt x 3)]
    rw [hV]
    simp [Nat.mod_eq_of_lt (V_lt x)]
  have e0 := mul_pow_mod_eq (a := W x 0) hs
  have e1 := mul_pow_mod_eq (a := W x 1) hs
  have e2 := mul_pow_mod_eq (a := W x 2) hs
  have e3 := mul_pow_mod_eq (a := W x 3) hs
  have hsum : V x * 2 ^ s = V y + (W x 3 / 2 ^ (64 - s)) * B ^ 4 := by
    rw [V_eq, V_eq, hw 0 (by norm_num), hw 1 (by norm_num),
      hw 2 (by norm_num), hw 3 (by norm_num)]
    simp [hs0]
    grind
  rw [hsum, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (V_lt y)]

theorem V_shift_right_of_words {x y : U256} {s : Nat} (hs : 0 < s) (hs64 : s < 64)
    (hw : ∀ i, i < 3 → W y i =
      W x i / 2 ^ s + (W x (i + 1) % 2 ^ s) * 2 ^ (64 - s))
    (hw3 : W y 3 = W x 3 / 2 ^ s) :
    V y = V x / 2 ^ s := by
  have hpow : 2 ^ (64 - s) * 2 ^ s = B := by
    rw [← pow_add]
    have e : 64 - s + s = 64 := by omega
    rw [e]
    rfl
  have mk_e : ∀ a : Nat, a = 2 ^ s * (a / 2 ^ s) + a % 2 ^ s := by
    intro a
    have h := Nat.div_add_mod a (2 ^ s)
    have e : a / 2 ^ s * 2 ^ s = 2 ^ s * (a / 2 ^ s) := by ring
    omega
  have e0 := mk_e (W x 0)
  have e1 := mk_e (W x 1)
  have e2 := mk_e (W x 2)
  have e3 := mk_e (W x 3)
  have hsum : V x = V y * 2 ^ s + W x 0 % 2 ^ s := by
    rw [V_eq, V_eq, hw 0 (by norm_num), hw 1 (by norm_num),
      hw 2 (by norm_num), hw3]
    simp
    grind
  have hmod : W x 0 % 2 ^ s < 2 ^ s := Nat.mod_lt _ (by positivity)
  have h := div_mod_eq_of_eq (b := 2 ^ s) (q := V y) (r := W x 0 % 2 ^ s)
    (by positivity) hsum hmod
  rw [h.1]


-- Scalar value helpers
theorem resolution_val : math.u256_math.U64_RESOLUTION.val = 64 := by unfold math.u256_math.U64_RESOLUTION; rfl
theorem num_words_const_val : math.u256_math.NUM_WORDS.val = 4 := by unfold math.u256_math.NUM_WORDS; rfl

theorem and_mask (x k : Nat) : x &&& (2 ^ k - 1) = x % 2 ^ k := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_and]

theorem lo_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x
      ⦃ r => r.val = x.val % B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
    math.u256_math.U64_MAX
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  step*
  have hcast : (UScalar.cast .U128 core.num.U64.MAX).val = 2 ^ 64 - 1 := by
    first | rfl | decide | scalar_tac | simp [core.num.U64.MAX]
  simp only [UScalar.val_and, hcast, and_mask, B]

theorem hi_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x
      ⦃ r => r.val = x.val / B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
    math.u256_math.U64_RESOLUTION
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  step*
  simp_all [B, Nat.shiftRight_eq_div_pow]

theorem lo_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x
      ⦃ r => r.val = x.val % B ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
    math.u256_math.U64_MAX
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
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
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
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
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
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

theorem mul_lt_B_mul_B {a b : Nat} (ha : a < B) (hb : b < B) :
    a * b < B * B := by
  apply Nat.mul_lt_mul_of_lt_of_le ha (le_of_lt hb) B_pos

theorem le_U128_max_of_mul_lt_B {a b : Nat} (ha : a < B) (hb : b < B) :
    a * b ≤ U128.max := by
  have h := mul_lt_B_mul_B ha hb
  have hBB : B * B = 2 ^ 128 := by simp [B]
  have hmax : U128.max = 2 ^ 128 - 1 := by norm_num [U128.max, Std.U128.numBits]
  omega

theorem mul_pow_mod_eq' {a s : Nat} (hs : s < 64) :
    (a * 2 ^ s) % B = (a % 2 ^ (64 - s)) * 2 ^ s := by
  have h := mul_pow_mod_eq (a := a) hs
  have hlt : (a % 2 ^ (64 - s)) * 2 ^ s < B := by
    have hmod : a % 2 ^ (64 - s) < 2 ^ (64 - s) :=
      Nat.mod_lt _ (by positivity)
    have hpow : 2 ^ (64 - s) * 2 ^ s = B := by
      rw [← pow_add]
      have e : 64 - s + s = 64 := by omega
      rw [e]; rfl
    have h1 : (a % 2 ^ (64 - s)) * 2 ^ s < 2 ^ (64 - s) * 2 ^ s :=
      Nat.mul_lt_mul_of_lt_of_le hmod (le_refl _) (by positivity)
    omega
  have heq : a * 2 ^ s = (a % 2 ^ (64 - s)) * 2 ^ s
      + B * (a / 2 ^ (64 - s)) := by
    have hd : a / 2 ^ (64 - s) * 2 ^ (64 - s) + a % 2 ^ (64 - s) = a := by
      have h3 := Nat.div_add_mod a (2 ^ (64 - s))
      have e : a / 2 ^ (64 - s) * 2 ^ (64 - s)
          = 2 ^ (64 - s) * (a / 2 ^ (64 - s)) := by ring
      omega
    have hpow : 2 ^ (64 - s) * 2 ^ s = B := by
      rw [← pow_add]
      have e : 64 - s + s = 64 := by omega
      rw [e]; rfl
    calc a * 2 ^ s
        = (a / 2 ^ (64 - s) * 2 ^ (64 - s) + a % 2 ^ (64 - s)) * 2 ^ s := by
          rw [hd]
    _ = (a % 2 ^ (64 - s)) * 2 ^ s + B * (a / 2 ^ (64 - s)) := by
          have h4 : a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
              = B * (a / 2 ^ (64 - s)) := by
            calc a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
                = (a / 2 ^ (64 - s)) * (2 ^ (64 - s) * 2 ^ s) := by ring
            _ = B * (a / 2 ^ (64 - s)) := by rw [hpow]; ring
          have h5 : (a / 2 ^ (64 - s) * 2 ^ (64 - s)
                + a % 2 ^ (64 - s)) * 2 ^ s
              = a / 2 ^ (64 - s) * 2 ^ (64 - s) * 2 ^ s
                + (a % 2 ^ (64 - s)) * 2 ^ s := by ring
          omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

theorem or_shift_left_val {a b s : Nat} (hs : s < 64) (hb : b < B) :
    ((a <<< s) % B) ||| (b >>> (64 - s))
      = (a * 2 ^ s) % B + b / 2 ^ (64 - s) := by
  have h1 : (a <<< s) % B = (a % 2 ^ (64 - s)) <<< s := by
    rw [Nat.shiftLeft_eq, mul_pow_mod_eq' hs, Nat.shiftLeft_eq]
  have h2 : b >>> (64 - s) = b / 2 ^ (64 - s) := Nat.shiftRight_eq_div_pow b _
  have h3 : b / 2 ^ (64 - s) < 2 ^ s := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ (64 - s) * 2 ^ s = B := by
      rw [← pow_add]
      have e : 64 - s + s = 64 := by omega
      rw [e]; rfl
    have e : 2 ^ s * 2 ^ (64 - s) = B := by
      rw [mul_comm]; exact hpow
    omega
  rw [h1, h2, ← Nat.shiftLeft_add_eq_or_of_lt h3, Nat.shiftLeft_eq,
    ← mul_pow_mod_eq' hs]


theorem or_shift_right_val {a b s : Nat} (hs : 0 < s) (hs64 : s < 64)
    (ha : a < B) :
    (a >>> s) ||| ((b <<< (64 - s)) % B)
      = a / 2 ^ s + (b % 2 ^ s) * 2 ^ (64 - s) := by
  have h1 : (b <<< (64 - s)) % B = (b % 2 ^ s) <<< (64 - s) := by
    rw [Nat.shiftLeft_eq]
    have h := mul_pow_mod_eq' (a := b) (s := 64 - s) (by omega)
    have e : 64 - (64 - s) = s := by omega
    rw [e] at h
    rw [h, Nat.shiftLeft_eq]
  have h2 : a >>> s = a / 2 ^ s := Nat.shiftRight_eq_div_pow a s
  have h3 : a / 2 ^ s < 2 ^ (64 - s) := by
    apply Nat.div_lt_of_lt_mul
    have hpow : 2 ^ s * 2 ^ (64 - s) = B := by
      rw [← pow_add]
      have e : s + (64 - s) = 64 := by omega
      rw [e]; rfl
    have e : 2 ^ (64 - s) * 2 ^ s = B := by rw [mul_comm]; exact hpow
    omega
  rw [h1, h2, Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt h3,
    Nat.shiftLeft_eq]
  omega
theorem new_spec (h l : Std.U128) :
    math.u256_math.U256Muldiv.new h l ⦃ y =>
      W y 0 = l.val % B ∧ W y 1 = l.val / B ∧
      W y 2 = h.val % B ∧ W y 3 = h.val / B ∧
      V y = l.val + B ^ 2 * h.val ⦄ := by
  unfold math.u256_math.U256Muldiv.new
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  step*
  have hl := Nat.mod_add_div l.val B
  have hh := Nat.mod_add_div h.val B
  simp only [W, V_eq]
  refine ⟨i_post, i1_post, i2_post, i3_post, ?_⟩
  change i.val + B * i1.val + B ^ 2 * i2.val + B ^ 3 * i3.val
    = l.val + B ^ 2 * h.val
  rw [i_post, i1_post, i2_post, i3_post]
  have hB2 : B ^ 2 * (h.val % B + B * (h.val / B)) = B ^ 2 * h.val := by
    rw [hh]
  have e3 : B ^ 3 * (h.val / B) = B ^ 2 * (B * (h.val / B)) := by ring
  have hdist : B ^ 2 * (h.val % B + B * (h.val / B))
      = B ^ 2 * (h.val % B) + B ^ 2 * (B * (h.val / B)) := by ring
  rw [hdist] at hB2
  omega

def num_words_post (x : U256) (n : Std.Usize) : Prop :=
  n.val ≤ 4 ∧ V x < B ^ n.val ∧
  (n.val = 0 ∨ B ^ (n.val - 1) ≤ V x) ∧
  (∀ i, n.val ≤ i → i < 4 → W x i = 0) ∧
  (n.val > 0 → W x (n.val - 1) ≠ 0)

theorem num_words_loop_spec (x : U256)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val ≤ 4)
    (hzero : ∀ i, iter.iter.end.val ≤ i → i < 4 → W x i = 0) :
    math.u256_math.U256Muldiv.num_words_loop iter x.items
      ⦃ n => num_words_post x n ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words_loop
  apply loop.spec_decr_nat (fun it => it.iter.end.val)
    (fun it => it.iter.start.val = 0 ∧ it.iter.end.val ≤ 4 ∧
      ∀ i, it.iter.end.val ≤ i → i < 4 → W x i = 0)
    _ _ _ ?_ ⟨hstart, hend, hzero⟩
  rintro it ⟨hs, he, hz⟩
  unfold math.u256_math.U256Muldiv.num_words_loop.body
  apply WP.spec_bind (rev_range_next_spec it)
  rintro ⟨o, it1⟩ ho
  cases o with
  | none =>
    by_cases hlt : it.iter.start.val < it.iter.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨i, hi, -⟩ := ho
      simp at hi
    · rw [if_neg hlt] at ho
      have hend0 : it.iter.end.val = 0 := by omega
      refine (WP.spec_ok _).mpr ?_
      unfold num_words_post
      refine ⟨by decide, ?_, Or.inl rfl, ?_, ?_⟩
      · have hV : V x = 0 := V_eq_zero_of_words_zero (fun i hi => hz i (by omega) hi)
        simp [hV]
      · intro i hi1 hi2
        exact hz i (by omega) hi2
      · intro hgt
        simp at hgt
  | some i =>
    by_cases hlt : it.iter.start.val < it.iter.end.val
    · rw [if_pos hlt] at ho
      obtain ⟨i', hi', hi'end, hstart1, hend1⟩ := ho
      have hii : i = i' := by simpa using hi'
      subst hii
      have _st_copy_spec := @copy_spec
      have _st_get_word_spec := @get_word_spec
      have _st_get_word_u128_spec := @get_word_u128_spec
      have _st_update_word_spec := @update_word_spec
      have _st_rev_range_next_spec := @rev_range_next_spec
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      step*
      all_goals
        try dsimp only at *
        solve
        | (unfold num_words_post
           have hWi : W x i.val = i1.val := by
             simp [W, i1_post, items_length, show i.val < 4 by omega]
           refine ⟨by omega, ?_, Or.inr ?_, ?_, ?_⟩
           · apply V_lt_of_zero_above (by omega)
             intro j hj1 hj2
             apply hz <;> omega
           · apply le_V_of_word_ne (by omega) (by omega)
             · intro j hj1 hj2
               apply hz <;> omega
             · rw [show i2.val - 1 = i.val by omega, hWi]
               simp_all
           · intro j hj1 hj2
             apply hz <;> omega
           · intro _
             rw [show i2.val - 1 = i.val by omega, hWi]
             simp_all)
        | (have hstart1' : it1.iter.start.val = 0 := by
             rw [hstart1]; exact hs
           refine ⟨by omega, by omega, ?_, by omega⟩
           intro j hj1 hj2
           by_cases hji : j = i.val
           · subst hji
             have hWi : W x i.val = i1.val := by
               simp [W, i1_post, items_length, show i.val < 4 by omega]
             rw [hWi]
             simp_all
           · apply hz <;> omega)
    · rw [if_neg hlt] at ho
      simp at ho

theorem num_words_spec (x : U256) :
    math.u256_math.U256Muldiv.num_words x ⦃ n => num_words_post x n ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  step*
  apply num_words_loop_spec
  · simp [iter_post]
  · simp [iter_post, s_post, items_length]
  · intro i hi1 hi2
    simp [iter_post, s_post, items_length] at hi1
    omega

theorem try_into_u128_spec (x : U256) :
    math.u256_math.U256Muldiv.try_into_u128 x ⦃ r =>
      match r with
      | core.result.Result.Ok u => u.val = V x
      | core.result.Result.Err _ => B ^ 2 ≤ V x ⦄ := by
  unfold math.u256_math.U256Muldiv.try_into_u128
  apply WP.spec_bind (num_words_spec x)
  intro i i_post
  obtain ⟨hi4, hVlt, hor, hzero, htop⟩ := i_post
  by_cases hi : 2 < i.val
  · have hcond : i > 2#usize := by
      show (2#usize).val < i.val
      simp
      omega
    rw [if_pos hcond]
    simp only [WP.spec_ok]
    rcases hor with h|h
    · omega
    · have hpow : B ^ 2 ≤ B ^ (i.val - 1) :=
        Nat.pow_le_pow_right B_pos (by omega)
      omega
  · have hcond : ¬ i > 2#usize := by
      show ¬ (2#usize).val < i.val
      simp
      omega
    rw [if_neg hcond]
    have hw2 : W x 2 = 0 := hzero 2 (by omega) (by norm_num)
    have hw3 : W x 3 = 0 := hzero 3 (by omega) (by norm_num)
    have hV : V x = W x 0 + B * W x 1 := by
      rw [V_eq, hw2, hw3]; ring
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    step*
    all_goals
      solve
      | omega
      | simp [resolution_val]
      | (simp [resolution_val] at *; omega)
      | (rw [hV]
         have hw0 : W x 0 < 2 ^ 128 := by
           have h := W_lt x 0
           norm_num [B] at h ⊢
           omega
         have hw1 : W x 1 < 2 ^ 128 := by
           have h := W_lt x 1
           norm_num [B] at h ⊢
           omega
         have hlt2 : W x 1 * 2 ^ 64 < B * B := by
           have h := Nat.mul_lt_mul_of_lt_of_le (W_lt x 1) (le_refl B) B_pos
           norm_num [B] at h ⊢
           omega
         have hor := or_mul_pow (a := W x 1) (b := W x 0) (W_lt x 0)
         simp only [resolution_val, i1_post, i2_post, i3_post, i4_post,
           i5_post, i6_post, Nat.shiftLeft_eq, Std.UScalar.val_or,
           UScalar.cast_val_eq]
         rw [← W_list x 0 (by norm_num), ← W_list x 1 (by norm_num)]
         simp only [Std.U128.size, show UScalarTy.U128.numBits = 128 from rfl, show Std.U128.numBits = 128 by norm_num [Std.U128.numBits]]
         rw [Nat.mod_eq_of_lt hw0, Nat.mod_eq_of_lt hw1]
         have hlt3 : W x 1 * 2 ^ 64 < 2 ^ 128 := by
           norm_num [B] at hlt2 ⊢
           omega
         rw [Nat.mod_eq_of_lt hlt3, hor]
         norm_num [B]
         ring)
theorem correction_spec (d1 d12 : Std.U128) {s2 d0 q S Vd P slow : Nat}
    (hvt : B ≤ 2 * d1.val) (hvtB : d1.val < B) (hvt2 : d12.val < B)
    (hs2 : s2 < B) (hP : 0 < P)
    (hVlo : P * (d1.val * B + d12.val) ≤ Vd)
    (hVhi : Vd < P * (d1.val * B + d12.val + 1))
    (hS : S = P * (d0 * B + s2) + slow) (hslow : slow < P)
    (hqV : q * Vd ≤ S) (hSlt : S < (q + 1) * Vd) (hVd : 0 < Vd)
    (hqB : q < B) (hd0bound : d0 < d1.val * B + B)
    (qhat rhat cmp1 cmp2 : Std.U128)
    (hqhat : qhat.val ≤ B + 1) (hrhat : rhat.val < B)
    (hd0 : d0 = qhat.val * d1.val + rhat.val)
    (hcmp1 : cmp1.val = rhat.val * B + s2)
    (hcmp2 : cmp2.val = qhat.val * d12.val)
    (hqle : q ≤ qhat.val) :
    math.u256_math.div_loop_loop0 d1 qhat rhat d12 cmp1 cmp2
      ⦃ r => r.val < B ∧ q ≤ r.val ∧ r.val ≤ q + 1 ⦄ := by
  unfold math.u256_math.div_loop_loop0
  apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1.val ≤ B + 1 ∧ st.2.1.val < B ∧
      d0 = st.1.val * d1.val + st.2.1.val ∧
      st.2.2.1.val = st.2.1.val * B + s2 ∧
      st.2.2.2.val = st.1.val * d12.val ∧ q ≤ st.1.val)
    _ _ _ ?_ ⟨hqhat, hrhat, hd0, hcmp1, hcmp2, hqle⟩
  rintro ⟨a, b, c1, c2⟩ ⟨ha, hb, hd, hc1, hc2, hqa⟩
  dsimp only at ha hb hd hc1 hc2 hqa
  have hB2 : 2 ≤ B := B_ge
  unfold math.u256_math.div_loop_loop0.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  step*
  ·
    show 1 ≤ a.val
    have hpos : 0 < i.val := by
      by_contra hc
      push Not at hc
      have : i.val = 0 := by omega
      simp_all
    rw [i_post] at hpos
    by_contra hc
    push Not at hc
    have : a.val / B = 0 := Nat.div_eq_of_lt (by omega)
    omega
  ·
    have hmax : Std.U128.max = 340282366920938463463374607431768211455 := by
      norm_num [Std.U128.max, Std.UScalar.max, Std.U128.numBits]
    rw [hmax]
    norm_num [B] at hb hvtB ⊢
    omega
  ·
    have hqalt : q < a.val := by
      have hpos : 0 < i.val := by
        by_contra hc
        push Not at hc
        have hz : i.val = 0 := by omega
        simp_all
      rw [i_post] at hpos
      have hge : B ≤ a.val := by
        by_contra hc
        push Not at hc
        have hz : a.val / B = 0 := Nat.div_eq_of_lt hc
        omega
      omega
    have hrhat1 : B ≤ rhat1.val := by
      by_contra hc
      push Not at hc
      have hzero : i1.val = 0 := by
        rw [i1_post]
        exact Nat.div_eq_of_lt hc
      simp_all
    have hd0' : d0 = qhat1.val * d1.val + rhat1.val := by
      have h1 : qhat1.val = a.val - 1 := qhat1_post
      have h2 : rhat1.val = b.val + d1.val := rhat1_post
      rw [h1, h2]
      have h3 : (a.val - 1) * d1.val = a.val * d1.val - d1.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d1.val ≤ a.val * d1.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨?_, by omega, ?_⟩
    · by_contra hc
      push Not at hc
      have hmul : B * d1.val ≤ qhat1.val * d1.val :=
        Nat.mul_le_mul_right _ hc
      have h5 : d1.val ≤ B * d1.val := Nat.le_mul_of_pos_left _ B_pos
      have h6 : B * d1.val = d1.val * B := by ring
      omega
    · exact qhat_le_of_rhat (B := B) hB2 (by omega) hvtB hvt2 hs2 hP
        hVlo hVhi hS hslow hd0' hqV hSlt hVd (by omega) hrhat1
  ·
    rw [hc2]
    have h1 : d12.val ≤ a.val * d12.val :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  ·
    have hqalt : q < a.val := by
      have hpos : 0 < i.val := by
        by_contra hc
        push Not at hc
        have hz : i.val = 0 := by omega
        simp_all
      rw [i_post] at hpos
      have hge : B ≤ a.val := by
        by_contra hc
        push Not at hc
        have hz : a.val / B = 0 := Nat.div_eq_of_lt hc
        omega
      omega
    have hrhat1 : rhat1.val < B := by
      by_contra hc
      push Not at hc
      have hpos : 0 < i1.val := by
        rw [i1_post]
        exact Nat.div_pos hc B_pos
      have hzero : i1.val = 0 := by
        by_contra hne
        have htrue : (i1 != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hcon
          apply hne
          have hv := congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption : ¬ (i1 != 0#u64) = true) htrue
      omega
    refine ⟨by omega, hrhat1, ?_, ?_, ?_, by omega, by omega⟩
    · have h1 : qhat1.val = a.val - 1 := qhat1_post
      have h2 : rhat1.val = b.val + d1.val := rhat1_post
      rw [h1, h2]
      have h3 : (a.val - 1) * d1.val = a.val * d1.val - d1.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d1.val ≤ a.val * d1.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hc1mod : c1.val % B = s2 := by
        rw [hc1]
        have e : b.val * B + s2 = s2 + b.val * B := by ring
        simp [e, Nat.add_mod, Nat.mod_eq_of_lt hs2]
      have hmod : rhat1.val % B = rhat1.val := Nat.mod_eq_of_lt hrhat1
      rw [cmp11_post, i2_post, i3_post, hc1mod, hmod]
    · rw [cmp21_post]
      have h1 : qhat1.val = a.val - 1 := qhat1_post
      rw [h1]
      have h3 : (a.val - 1) * d12.val = a.val * d12.val - d12.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d12.val ≤ a.val * d12.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  ·
    have hmax : Std.U128.max = 340282366920938463463374607431768211455 := by
      norm_num [Std.U128.max, Std.UScalar.max, Std.U128.numBits]
    rw [hmax]
    norm_num [B] at hb hvtB ⊢
    omega
  ·
    have hqalt : q < a.val := by
      by_cases hhi : B ≤ a.val
      · omega
      · have hc : c1.val < c2.val := by
          have h : c2 > c1 := by assumption
          exact_mod_cast h
        exact qhat_gt_of_fail (B := B) hB2 (by omega) hP hVlo hS hslow
          hd hqV hSlt hVd (by omega)
    have hrhat1 : B ≤ rhat1.val := by
      by_contra hc
      push Not at hc
      have hzero : i1.val = 0 := by
        rw [i1_post]
        exact Nat.div_eq_of_lt hc
      simp_all
    have hd0' : d0 = qhat1.val * d1.val + rhat1.val := by
      have h1 : qhat1.val = a.val - 1 := qhat1_post
      have h2 : rhat1.val = b.val + d1.val := rhat1_post
      rw [h1, h2]
      have h3 : (a.val - 1) * d1.val = a.val * d1.val - d1.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d1.val ≤ a.val * d1.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine ⟨?_, by omega, ?_⟩
    · by_contra hc
      push Not at hc
      have hmul : B * d1.val ≤ qhat1.val * d1.val :=
        Nat.mul_le_mul_right _ hc
      have h5 : d1.val ≤ B * d1.val := Nat.le_mul_of_pos_left _ B_pos
      have h6 : B * d1.val = d1.val * B := by ring
      omega
    · exact qhat_le_of_rhat (B := B) hB2 (by omega) hvtB hvt2 hs2 hP
        hVlo hVhi hS hslow hd0' hqV hSlt hVd (by omega) hrhat1
  ·
    rw [hc2]
    have h1 : d12.val ≤ a.val * d12.val :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  ·
    have hqalt : q < a.val := by
      by_cases hhi : B ≤ a.val
      · omega
      · have hc : c1.val < c2.val := by
          have h : c2 > c1 := by assumption
          exact_mod_cast h
        exact qhat_gt_of_fail (B := B) hB2 (by omega) hP hVlo hS hslow
          hd hqV hSlt hVd (by omega)
    have hrhat1 : rhat1.val < B := by
      by_contra hc
      push Not at hc
      have hpos : 0 < i1.val := by
        rw [i1_post]
        exact Nat.div_pos hc B_pos
      have hzero : i1.val = 0 := by
        by_contra hne
        have htrue : (i1 != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hcon
          apply hne
          have hv := congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption : ¬ (i1 != 0#u64) = true) htrue
      omega
    refine ⟨by omega, hrhat1, ?_, ?_, ?_, by omega, by omega⟩
    · have h1 : qhat1.val = a.val - 1 := qhat1_post
      have h2 : rhat1.val = b.val + d1.val := rhat1_post
      rw [h1, h2]
      have h3 : (a.val - 1) * d1.val = a.val * d1.val - d1.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d1.val ≤ a.val * d1.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hc1mod : c1.val % B = s2 := by
        rw [hc1]
        have e : b.val * B + s2 = s2 + b.val * B := by ring
        simp [e, Nat.add_mod, Nat.mod_eq_of_lt hs2]
      have hmod : rhat1.val % B = rhat1.val := Nat.mod_eq_of_lt hrhat1
      rw [cmp11_post, i2_post, i3_post, hc1mod, hmod]
    · rw [cmp21_post]
      have h1 : qhat1.val = a.val - 1 := qhat1_post
      rw [h1]
      have h3 : (a.val - 1) * d12.val = a.val * d12.val - d12.val := by
        rw [Nat.sub_mul, Nat.one_mul]
      have h4 : d12.val ≤ a.val * d12.val :=
        Nat.le_mul_of_pos_left _ (by omega)
      omega
  · have haB : a.val < B := by
      have hz : i.val = 0 := by
        by_contra hne
        have htrue : (i != 0#u64) = true := by
          simp only [bne_iff_ne, ne_eq]
          intro hcon
          apply hne
          have hv := congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption : ¬ (i != 0#u64) = true) htrue
      rw [i_post] at hz
      by_contra hc
      push Not at hc
      have hpos : 0 < a.val / B := Nat.div_pos hc B_pos
      omega
    refine ⟨haB, hqa, ?_⟩
    exact qhat_le_of_pass (B := B) hB2 (by omega) hvtB hvt2 hs2 hP
      hVlo hVhi hS hslow hd hqV hSlt hVd haB (by
        have h : ¬ c2 > c1 := by assumption
        have h2 : ¬ c1.val < c2.val := by
          intro hc
          apply h
          exact_mod_cast hc
        omega)

theorem mulsub_spec (index : Std.Usize) (dividend divisor : U256)
    (qhat : Std.U128) (hqhat : qhat.val < B) (nv : Nat)
    (hj : index.val + nv ≤ 4)
    (iter : core.ops.range.Range Std.Usize) (cur : U256) (k : Std.U128)
    (ht : iter.start.val ≤ nv) (hend : iter.end.val = nv)
    (hk : k.val < B)
    (heq : (seg dividend index.val iter.start.val : Int)
      - qhat.val * seg divisor 0 iter.start.val
      = seg cur index.val iter.start.val - k.val * B ^ iter.start.val)
    (hout : ∀ i, i < index.val ∨ index.val + iter.start.val ≤ i →
      W cur i = W dividend i) :
    math.u256_math.div_loop_loop1 iter index cur divisor qhat k
      ⦃ r => r.2.val < B ∧
        (seg dividend index.val nv : Int) - qhat.val * seg divisor 0 nv
          = seg r.1 index.val nv - r.2.val * B ^ nv ∧
        ∀ i, i < index.val ∨ index.val + nv ≤ i → W r.1 i = W dividend i ⦄ := by
  unfold math.u256_math.div_loop_loop1
  apply loop.spec_decr_nat (fun st => nv - st.1.start.val)
    (fun st => st.1.start.val ≤ nv ∧ st.1.end.val = nv ∧ st.2.2.val < B ∧
      (seg dividend index.val st.1.start.val : Int)
        - qhat.val * seg divisor 0 st.1.start.val
        = seg st.2.1 index.val st.1.start.val
          - st.2.2.val * B ^ st.1.start.val ∧
      ∀ i, i < index.val ∨ index.val + st.1.start.val ≤ i →
        W st.2.1 i = W dividend i)
    _ _ _ ?_ ⟨ht, hend, hk, heq, hout⟩
  rintro ⟨it, cur1, kold⟩ ⟨ht1, hend1, hk1, heq1, hout1⟩
  dsimp only at ht1 hend1 hk1 heq1 hout1
  unfold math.u256_math.div_loop_loop1.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  step*
  · have hstart : it.start.val = nv := by
      have hnot : ¬ it.start.val < it.end.val := by
        intro hlt
        simp [hlt] at o_post
        simp_all
      omega
    refine ⟨hk1, ?_, ?_⟩
    · rw [← hstart]; exact heq1
    · intro j hj
      apply hout1
      omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i1_post]
    exact le_U128_max_of_mul_lt_B hqhat (W_lt divisor i.val)
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hle : index.val + i.val ≤ 4 := by omega
    have hmax : 4 ≤ Std.Usize.max := by scalar_tac
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i2_post]; omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i2_post]; omega
  · simp [resolution_val]
  · simp [resolution_val]
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hiter1 : iter1.start.val = it.start.val + 1 := by
      simp [hlt] at o_post
      omega
    have hword : W cur1 (index.val + it.start.val)
        = W dividend (index.val + it.start.val) :=
      hout1 _ (Or.inr (le_refl _))
    have htval : t.val = ((W dividend (index.val + it.start.val)
          + (B * B - kold.val)) % (B * B)
        + (B * B - p.val % B)) % (B * B) := by
      simp [t_post, i4_post, i3_post, i2_post, hi_eq, hword, i5_post, B]
      have hsize : Std.U128.size = B * B := by
        norm_num [Std.U128.size, Std.U128.numBits, B]
      rw [hsize]
      simp only [Nat.add_mod, Nat.mod_mod]
      norm_num [B]
    have hphi : p.val / B = i8.val := by
      rw [i8_post]
      have hlt2 : p.val / B < B := by
        apply Nat.div_lt_of_lt_mul
        have hprod : p.val < B * B := by
          rw [p_post, i1_post]
          exact mul_lt_B_mul_B hqhat (W_lt divisor i.val)
        omega
      simp only [UScalar.cast_val_eq, i7_post, resolution_val, Nat.shiftRight_eq_div_pow, show UScalarTy.U64.numBits = 64 from rfl]
      unfold B at hlt2 ⊢
      rw [Nat.mod_eq_of_lt hlt2]
    have hthi : t.val / B = i10.val := by
      rw [i10_post]
      have hlt2 : t.val / B < B := by
        apply Nat.div_lt_of_lt_mul
        have htlt : t.val < B * B := by
          rw [htval]
          apply Nat.mod_lt
          simp [B]
        omega
      simp only [UScalar.cast_val_eq, i9_post, resolution_val, Nat.shiftRight_eq_div_pow, show UScalarTy.U64.numBits = 64 from rfl]
      unfold B at hlt2 ⊢
      rw [Nat.mod_eq_of_lt hlt2]
    have hknext : k1.val = (p.val / B + (B - t.val / B)) % B := by
      simp [k1_post, i11_post, ← hphi, ← hthi, B, Std.U64.size, Std.U64.numBits]
    obtain ⟨hmul, hknext_lt⟩ := mulsub_word (B := B) (by simp [B])
      hqhat (W_lt divisor it.start.val)
      (W_lt dividend (index.val + it.start.val)) hk1
      (p := p.val) (plo := p.val % B) (phi := p.val / B)
      (t := t.val) (tlo := t.val % B) (thi := t.val / B)
      (Knext := k1.val)
      (by rw [p_post, i1_post, hi_eq]) rfl rfl htval rfl rfl hknext
    have hend2 : iter1.end.val = nv := by
      have h := congrArg (fun x : Std.Usize => x.val) o_post1
      omega
    refine ⟨by omega, hend2, hknext_lt, ?_, ?_, by omega⟩
    · have hseg1 : seg dividend1 index.val iter1.start.val
          = seg cur1 index.val it.start.val
            + (t.val % B) * B ^ it.start.val := by
        rw [hiter1, seg_succ]
        have hcong : seg dividend1 index.val it.start.val
            = seg cur1 index.val it.start.val := by
          apply seg_congr
          intro j hj
          apply dividend1_post1
          omega
        rw [hcong]
        congr 1
        have h1 : W dividend1 (index.val + it.start.val) = t.val % B := by
          have h2 := dividend1_post
          rw [i2_post, hi_eq] at h2
          rw [h2, i6_post]
        rw [h1]
      have hseg2 : seg dividend index.val iter1.start.val
          = seg dividend index.val it.start.val
            + W dividend (index.val + it.start.val) * B ^ it.start.val := by
        rw [hiter1, seg_succ]
      have hseg3 : seg divisor 0 iter1.start.val
          = seg divisor 0 it.start.val
            + W divisor it.start.val * B ^ it.start.val := by
        rw [hiter1, seg_succ]
        simp
      rw [hseg1, hseg2, hseg3]
      have hp_eq : p.val = qhat.val * W divisor it.start.val := by
        rw [p_post, i1_post, hi_eq]
      have hpow : (B : Int) ^ iter1.start.val
          = (B : Int) ^ it.start.val * B := by
        rw [hiter1, pow_succ]
      rw [hpow]
      have hp_eq' : (p.val : Int)
          = qhat.val * W divisor it.start.val := by
        exact_mod_cast hp_eq
      push_cast
      push_cast at heq1 hmul
      have h2 : ((B : Int) ^ it.start.val)
            * ((W dividend (index.val + it.start.val) : Int)
              - kold.val - p.val)
          = ((B : Int) ^ it.start.val)
            * ((t.val % B : Int) - B * k1.val) := by
        rw [hmul]
      push_cast at h2
      have h3 : ((B : Int) ^ it.start.val) * p.val
          = ((B : Int) ^ it.start.val)
            * (qhat.val * W divisor it.start.val) := by
        rw [hp_eq']
      ring_nf at heq1 h2 h3 ⊢
      linarith [heq1, h2, h3]
    · intro j hj
      have h1 : W dividend1 j = W cur1 j := by
        apply dividend1_post1
        omega
      rw [h1]
      apply hout1
      omega

theorem addback_spec (index : Std.Usize) (dividend divisor : U256) (nv : Nat)
    (hj : index.val + nv ≤ 4)
    (iter : core.ops.range.Range Std.Usize) (cur : U256)
    (k tval : Std.U128)
    (ht : iter.start.val ≤ nv) (hend : iter.end.val = nv)
    (hk : k.val ≤ 1)
    (heq : seg cur index.val iter.start.val + k.val * B ^ iter.start.val
      = seg dividend index.val iter.start.val + seg divisor 0 iter.start.val)
    (hout : ∀ i, i < index.val ∨ index.val + iter.start.val ≤ i →
      W cur i = W dividend i) :
    math.u256_math.div_loop_loop2 iter index cur divisor k tval
      ⦃ r => r.2.val ≤ 1 ∧
        seg r.1 index.val nv + r.2.val * B ^ nv
          = seg dividend index.val nv + seg divisor 0 nv ∧
        ∀ i, i < index.val ∨ index.val + nv ≤ i → W r.1 i = W dividend i ⦄ := by
  unfold math.u256_math.div_loop_loop2
  apply loop.spec_decr_nat (fun st => nv - st.1.start.val)
    (fun st => st.1.start.val ≤ nv ∧ st.1.end.val = nv ∧ st.2.2.1.val ≤ 1 ∧
      seg st.2.1 index.val st.1.start.val
          + st.2.2.1.val * B ^ st.1.start.val
        = seg dividend index.val st.1.start.val
          + seg divisor 0 st.1.start.val ∧
      ∀ i, i < index.val ∨ index.val + st.1.start.val ≤ i →
        W st.2.1 i = W dividend i)
    _ _ _ ?_ ⟨ht, hend, hk, heq, hout⟩
  rintro ⟨it, cur1, kold, tv1⟩ ⟨ht1, hend1, hk1, heq1, hout1⟩
  dsimp only at ht1 hend1 hk1 heq1 hout1
  unfold math.u256_math.div_loop_loop2.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  step*
  · have hstart : it.start.val = nv := by
      have hnot : ¬ it.start.val < it.end.val := by
        intro hlt
        simp [hlt] at o_post
        simp_all
      omega
    refine ⟨hk1, ?_, ?_⟩
    · rw [← hstart]; exact heq1
    · intro j hj
      apply hout1
      omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hle : index.val + i.val ≤ 4 := by omega
    have hmax : 4 ≤ Std.Usize.max := by scalar_tac
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i1_post]; omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i1_post]; omega
  · simp [resolution_val]
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hiter1 : iter1.start.val = it.start.val + 1 := by
      simp [hlt] at o_post
      omega
    have hword : W cur1 (index.val + it.start.val)
        = W dividend (index.val + it.start.val) :=
      hout1 _ (Or.inr (le_refl _))
    have htval : t1.val = (W dividend (index.val + it.start.val)
        + W divisor it.start.val + kold.val) % (B * B) := by
      simp [t1_post, i4_post, i2_post, i3_post, i1_post, hi_eq, hword, B,
        Std.U128.size, Std.U128.numBits, Nat.add_mod]
    obtain ⟨hadd, hknext_le, -⟩ := addback_word (B := B) (by simp [B])
      (W_lt dividend (index.val + it.start.val))
      (W_lt divisor it.start.val) hk1
      (t := t1.val) (tlo := t1.val % B) (Knext := k1.val)
      htval rfl (by
        rw [k1_post, resolution_val, Nat.shiftRight_eq_div_pow]
        rfl)
    have hend2 : iter1.end.val = nv := by
      have h := congrArg (fun x : Std.Usize => x.val) o_post1
      omega
    refine ⟨by omega, hend2, hknext_le, ?_, ?_, by omega⟩
    · have hseg1 : seg dividend1 index.val iter1.start.val
          = seg cur1 index.val it.start.val
            + (t1.val % B) * B ^ it.start.val := by
        rw [hiter1, seg_succ]
        have hcong : seg dividend1 index.val it.start.val
            = seg cur1 index.val it.start.val := by
          apply seg_congr
          intro j hj
          apply dividend1_post1
          omega
        rw [hcong]
        congr 1
        have h1 : W dividend1 (index.val + it.start.val) = t1.val % B := by
          have h2 := dividend1_post
          rw [i1_post, hi_eq] at h2
          rw [h2, i5_post]
        rw [h1]
      have hseg2 : seg dividend index.val iter1.start.val
          = seg dividend index.val it.start.val
            + W dividend (index.val + it.start.val) * B ^ it.start.val := by
        rw [hiter1, seg_succ]
      have hseg3 : seg divisor 0 iter1.start.val
          = seg divisor 0 it.start.val
            + W divisor it.start.val * B ^ it.start.val := by
        rw [hiter1, seg_succ]
        simp
      rw [hseg1, hseg2, hseg3]
      have hpow : B ^ iter1.start.val = B ^ it.start.val * B := by
        rw [hiter1, pow_succ]
      rw [hpow]
      have h2 : (B ^ it.start.val) * (t1.val % B + B * k1.val)
          = (B ^ it.start.val)
            * (W dividend (index.val + it.start.val)
              + W divisor it.start.val + kold.val) := by
        rw [hadd]
      ring_nf at heq1 h2 ⊢
      linarith [heq1, h2]
    · intro j hj
      have h1 : W dividend1 j = W cur1 j := by
        apply dividend1_post1
        omega
      rw [h1]
      apply hout1
      omega
theorem shift_left_loop0_spec (s : Std.U32) (x : U256) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_left_loop0 s x
      ⦃ r => r.1 = s ∧ r.2 = x ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left_loop0
  apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1 = s ∧ st.2 = x) _ _ _ ?_ ⟨rfl, rfl⟩
  rintro ⟨s1, x1⟩ ⟨rfl, rfl⟩
  unfold math.u256_math.U256Muldiv.shift_left_loop0.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  have _st_addback_spec := @addback_spec
  step*
  all_goals
    solve
    | (simp [resolution_val] at *; omega)
    | simp_all [resolution_val]

theorem shift_right_loop0_spec (s : Std.U32) (x : U256) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_right_loop0 s x
      ⦃ r => r.1 = s ∧ r.2 = x ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1 = s ∧ st.2 = x) _ _ _ ?_ ⟨rfl, rfl⟩
  rintro ⟨s1, x1⟩ ⟨rfl, rfl⟩
  unfold math.u256_math.U256Muldiv.shift_right_loop0.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  have _st_addback_spec := @addback_spec
  step*
  all_goals
    solve
    | (simp [resolution_val] at *; omega)
    | simp_all [resolution_val]

theorem shift_left_loop1_spec (x : U256) (s : Std.U32)
    (hs0 : 0 < s.val) (hs : s.val < 64)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (cur : U256)
    (hstart : iter.iter.start.val = 1) (hend : iter.iter.end.val ≤ 4)
    (hend1 : 1 ≤ iter.iter.end.val)
    (hhi : ∀ i, iter.iter.end.val ≤ i → i < 4 → W cur i =
      (W x i * 2 ^ s.val) % B + W x (i - 1) / 2 ^ (64 - s.val))
    (hlo : ∀ i, i < iter.iter.end.val → W cur i = W x i) :
    math.u256_math.U256Muldiv.shift_left_loop1 iter s cur
      ⦃ y => ∀ i, 1 ≤ i → i < 4 → W y i =
          (W x i * 2 ^ s.val) % B + W x (i - 1) / 2 ^ (64 - s.val) ∧
        W y 0 = W x 0 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left_loop1
  apply loop.spec_decr_nat (fun st => st.1.iter.end.val)
    (fun st => st.1.iter.start.val = 1 ∧ st.1.iter.end.val ≤ 4 ∧
      1 ≤ st.1.iter.end.val ∧
      (∀ i, st.1.iter.end.val ≤ i → i < 4 → W st.2 i =
        (W x i * 2 ^ s.val) % B + W x (i - 1) / 2 ^ (64 - s.val)) ∧
      ∀ i, i < st.1.iter.end.val → W st.2 i = W x i)
    _ _ _ ?_ ⟨hstart, hend, hend1, hhi, hlo⟩
  rintro ⟨it, cur1⟩ ⟨hs1, he1, he11, hhi1, hlo1⟩
  dsimp only at hs1 he1 he11 hhi1 hlo1
  unfold math.u256_math.U256Muldiv.shift_left_loop1.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  have _st_addback_spec := @addback_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  step*
  · simp [resolution_val]
    omega
  · rw [i5_post, resolution_val]
    omega
  · have hlt : it.iter.start.val < it.iter.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    obtain ⟨i', hi', hi'end, hstart1, hend1'⟩ := by
      simpa [hlt] using o_post
    have hii : i = i' := by simp_all
    subst hii
    have hi1 : W cur1 i.val = W x i.val := hlo1 i.val (by omega)
    have hi4 : W cur1 (i.val - 1) = W x (i.val - 1) :=
      hlo1 (i.val - 1) (by omega)
    have h1 : i1.val = W x i.val := by
      rw [i1_post, ← W_list cur1 i.val (by omega), hi1]
    have h4 : i4.val = W x (i.val - 1) := by
      have e : i3.val = i.val - 1 := i3_post
      rw [i4_post, ← W_list cur1 i3.val (by omega), e, hi4]
    have hi7 : i7.val = (W x i.val * 2 ^ s.val) % B
        + W x (i.val - 1) / 2 ^ (64 - s.val) := by
      rw [i7_post, Std.UScalar.val_or, i2_post, i6_post, h1, h4,
        i5_post, resolution_val]
      have hsize : Std.U64.size = B := by
        norm_num [Std.U64.size, Std.U64.numBits, B]
      rw [hsize]
      exact or_shift_left_val hs (W_lt x (i.val - 1))
    have hWnew : ∀ j, W { items := a } j
        = if j = i.val then i7.val else W cur1 j := by
      intro j
      by_cases hj : j = i.val
      · simp [hj, W, a_post, items_length, show i.val < 4 by omega]
      · simp [hj, W, a_post]
    have hend2 : iter1.iter.end.val + 1 = it.iter.end.val := hend1'
    have hstart2 : iter1.iter.start.val = 1 := by
      have h := congrArg (fun x : Std.Usize => x.val) hstart1
      omega
    refine ⟨hstart2, by omega, by omega, ?_, ?_, by omega⟩
    · intro j hj1 hj2
      rw [hWnew j]
      by_cases hj : j = i.val
      · simp [hj, hi7]
      · simp [hj]
        apply hhi1 <;> omega
    · intro j hj
      rw [hWnew j]
      have hjne : j ≠ i.val := by omega
      simp [hjne]
      exact hlo1 j (by omega)

theorem shift_right_loop1_spec (x : U256) (s : Std.U32)
    (hs0 : 0 < s.val) (hs : s.val < 64)
    (iter : core.ops.range.Range Std.Usize) (cur : U256)
    (hstart : iter.start.val ≤ 3) (hend : iter.end.val = 3)
    (hlo : ∀ i, i < iter.start.val → W cur i =
      W x i / 2 ^ s.val + (W x (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val))
    (hhi : ∀ i, iter.start.val ≤ i → W cur i = W x i) :
    math.u256_math.U256Muldiv.shift_right_loop1 iter s cur
      ⦃ y => (∀ i, i < 3 → W y i =
          W x i / 2 ^ s.val + (W x (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
        W y 3 = W x 3 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  apply loop.spec_decr_nat (fun st => 3 - st.1.start.val)
    (fun st => st.1.start.val ≤ 3 ∧ st.1.end.val = 3 ∧
      (∀ i, i < st.1.start.val → W st.2 i =
        W x i / 2 ^ s.val + (W x (i + 1) % 2 ^ s.val) * 2 ^ (64 - s.val)) ∧
      ∀ i, st.1.start.val ≤ i → W st.2 i = W x i)
    _ _ _ ?_ ⟨hstart, hend, hlo, hhi⟩
  rintro ⟨it, cur1⟩ ⟨hs1, he1, hlo1, hhi1⟩
  dsimp only at hs1 he1 hlo1 hhi1
  unfold math.u256_math.U256Muldiv.shift_right_loop1.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  have _st_addback_spec := @addback_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  have _st_shift_left_loop1_spec := @shift_left_loop1_spec
  step*
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    simp [items_length]
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hle : i.val + 1 ≤ 4 := by omega
    have hmax : 4 ≤ Std.Usize.max := by scalar_tac
    show i.val + 1 ≤ Std.Usize.max
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    rw [i3_post]; simp [items_length]; omega
  · simp [resolution_val]
    omega
  · rw [i5_post, resolution_val]
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    simp [items_length]
    omega
  ·
    have hlt : it.start.val < it.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    have hi_eq : i.val = it.start.val := by
      have ho : o = some it.start := by
        simp [hlt] at o_post
        exact o_post.1
      simp_all [ho]
    have hiter1 : iter1.start.val = it.start.val + 1 := by
      simp [hlt] at o_post
      omega
    have hi1 : W cur1 i.val = W x i.val := hhi1 i.val (by omega)
    have hi4 : W cur1 (i.val + 1) = W x (i.val + 1) :=
      hhi1 (i.val + 1) (by omega)
    have h1 : i1.val = W x i.val := by
      rw [i1_post, ← W_list cur1 i.val (by omega), hi1]
    have h4 : i4.val = W x (i.val + 1) := by
      have e : i3.val = i.val + 1 := i3_post
      rw [i4_post, ← W_list cur1 i3.val (by omega), e, hi4]
    have hi7 : i7.val = W x i.val / 2 ^ s.val
        + (W x (i.val + 1) % 2 ^ s.val) * 2 ^ (64 - s.val) := by
      rw [i7_post, Std.UScalar.val_or, i2_post, i6_post, h1, h4,
        i5_post, resolution_val]
      have hsize : Std.U64.size = B := by
        norm_num [Std.U64.size, Std.U64.numBits, B]
      rw [hsize]
      exact or_shift_right_val hs0 hs (W_lt x i.val)
    have hWnew : ∀ j, W { items := a } j
        = if j = i.val then i7.val else W cur1 j := by
      intro j
      by_cases hj : j = i.val
      · simp [hj, W, a_post, items_length, show i.val < 4 by omega]
      · simp [hj, W, a_post]
    have hend2 : iter1.end.val = 3 := by
      have h := congrArg (fun x : Std.Usize => x.val) o_post1
      omega
    refine ⟨by omega, hend2, ?_, ?_, by omega⟩
    · intro j hj
      rw [hWnew j]
      by_cases hji : j = i.val
      · simp [hji, hi7]
      · simp [hji]
        exact hlo1 j (by omega)
    · intro j hj
      rw [hWnew j]
      have hjne : j ≠ i.val := by omega
      simp [hjne]
      exact hhi1 j (by omega)

theorem shift_left_spec (x : U256) (s : Std.U32) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_left x s ⦃ y =>
      V y = (V x * 2 ^ s.val) % B ^ 4 ∧
      (s.val = 0 → y = x) ∧
      (∀ i, i < 4 → W y i =
        (W x i * 2 ^ s.val) % B + (if i = 0 ∨ s.val = 0 then 0
          else W x (i - 1) / 2 ^ (64 - s.val))) ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_left
  have hi_spec : (lift (Std.UScalar.cast Std.UScalarTy.U32
        math.u256_math.NUM_WORDS)) ⦃ i => i.val = 4 ⦄ := by
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    simp [i_post, num_words_const_val]
  apply WP.spec_bind hi_spec
  intro i hi
  have hi1_spec : (math.u256_math.U64_RESOLUTION * i)
      ⦃ i1 => i1.val = 256 ⦄ := by
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    all_goals solve | simp [resolution_val, hi] | (rw [resolution_val, hi]; norm_num [Std.U32.max, Std.U32.numBits]) | rw [i1_post, resolution_val, hi]
  apply WP.spec_bind hi1_spec
  intro i1 hi1
  have hcond : ¬ s ≥ i1 := by
    show ¬ i1.val ≤ s.val
    omega
  rw [if_neg hcond]
  apply WP.spec_bind (copy_spec x)
  intro result hresult
  rw [hresult]
  apply WP.spec_bind (shift_left_loop0_spec s x hs)
  intro st hst
  obtain ⟨hs1, hx1⟩ := hst
  obtain ⟨s1, result1⟩ := st
  simp only [] at hs1 hx1
  rw [hs1, hx1]
  by_cases hs0 : s.val = 0
  · have hcond2 : s = 0#u32 := by
      apply Std.UScalar.eq_of_val_eq
      simp [hs0]
    show (if s = 0#u32 then ok x else _) ⦃ y =>
      V y = (V x * 2 ^ s.val) % B ^ 4 ∧
      (s.val = 0 → y = x) ∧
      (∀ i, i < 4 → W y i =
        (W x i * 2 ^ s.val) % B + (if i = 0 ∨ s.val = 0 then 0
          else W x (i - 1) / 2 ^ (64 - s.val))) ⦄
    simp only [hcond2, ↓reduceIte]
    refine (WP.spec_ok _).mpr ⟨?_, fun _ => rfl, ?_⟩
    · simp [hs0, Nat.mod_eq_of_lt (V_lt x)]
    · intro i hi
      simp [hs0, Nat.mod_eq_of_lt (W_lt x i)]
  · have hcond2 : s ≠ 0#u32 := by
      intro hc
      apply hs0
      have h2 := congrArg Std.UScalar.val hc
      simpa using h2
    show (if s = 0#u32 then ok x else _) ⦃ y =>
      V y = (V x * 2 ^ s.val) % B ^ 4 ∧
      (s.val = 0 → y = x) ∧
      (∀ i, i < 4 → W y i =
        (W x i * 2 ^ s.val) % B + (if i = 0 ∨ s.val = 0 then 0
          else W x (i - 1) / 2 ^ (64 - s.val))) ⦄
    simp only [hcond2, ↓reduceIte]
    have hiter_spec : (core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          (core.ops.range.Range.Insts.DoubleEndedIterator
            core.iter.range.StepUsize)
          ⟨1#usize, math.u256_math.NUM_WORDS⟩)
        ⦃ iter => iter.iter.start.val = 1 ∧ iter.iter.end.val = 4 ⦄ := by
      have _st_copy_spec := @copy_spec
      have _st_get_word_spec := @get_word_spec
      have _st_get_word_u128_spec := @get_word_u128_spec
      have _st_update_word_spec := @update_word_spec
      have _st_rev_range_next_spec := @rev_range_next_spec
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      have _st_num_words_spec := @num_words_spec
      have _st_try_into_u128_spec := @try_into_u128_spec
      have _st_mulsub_spec := @mulsub_spec
      have _st_addback_spec := @addback_spec
      have _st_shift_right_loop0_spec := @shift_right_loop0_spec
      have _st_shift_left_loop1_spec := @shift_left_loop1_spec
      have _st_shift_right_loop1_spec := @shift_right_loop1_spec
      step*
      simp_all [num_words_const_val]
    apply WP.spec_bind hiter_spec
    intro iter hiter
    apply WP.spec_bind (shift_left_loop1_spec x s (by omega) hs iter x
      hiter.1 (by omega) (by omega)
      (fun i hi1 hi2 => by omega) (fun i hi => rfl))
    intro result2 result2_post
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    have hw : ∀ i, i < 4 → W { items := a } i =
        (W x i * 2 ^ s.val) % B + (if i = 0 ∨ s.val = 0 then 0
          else W x (i - 1) / 2 ^ (64 - s.val)) := by
      intro i hi
      by_cases hi0 : i = 0
      · subst hi0
        have h1 : W { items := a } 0 = i3.val := by
          simp [W, a_post, items_length]
        rw [h1, i3_post]
        have h2 : i2.val = W x 0 := by
          rw [i2_post, ← W_list result2 0 (by omega),
            (result2_post 1 (by omega) (by omega)).2]
        rw [h2]
        simp [hs0, Nat.shiftLeft_eq, B, Std.U64.size, Std.U64.numBits]
      · have h1 : W { items := a } i = W result2 i := by
          simp [W, a_post, hi0]
        rw [h1, (result2_post i (by omega) hi).1]
        simp [hi0, hs0]
    exact ⟨V_shift_left_of_words hs hw, by omega, hw⟩

theorem shift_right_spec (x : U256) (s : Std.U32) (hs : s.val < 64) :
    math.u256_math.U256Muldiv.shift_right x s ⦃ y =>
      V y = V x / 2 ^ s.val ∧
      (s.val = 0 → y = x) ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right
  have hi_spec : (lift (Std.UScalar.cast Std.UScalarTy.U32
        math.u256_math.NUM_WORDS)) ⦃ i => i.val = 4 ⦄ := by
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    simp [i_post, num_words_const_val]
  apply WP.spec_bind hi_spec
  intro i hi
  have hi1_spec : (math.u256_math.U64_RESOLUTION * i)
      ⦃ i1 => i1.val = 256 ⦄ := by
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    all_goals solve | simp [resolution_val, hi] | (rw [resolution_val, hi]; norm_num [Std.U32.max, Std.U32.numBits]) | rw [i1_post, resolution_val, hi]
  apply WP.spec_bind hi1_spec
  intro i1 hi1
  have hcond : ¬ s ≥ i1 := by
    show ¬ i1.val ≤ s.val
    omega
  rw [if_neg hcond]
  apply WP.spec_bind (copy_spec x)
  intro result hresult
  rw [hresult]
  apply WP.spec_bind (shift_right_loop0_spec s x hs)
  intro st hst
  obtain ⟨hs1, hx1⟩ := hst
  obtain ⟨s1, result1⟩ := st
  simp only [] at hs1 hx1
  rw [hs1, hx1]
  by_cases hs0 : s.val = 0
  · have hcond2 : s = 0#u32 := by
      apply Std.UScalar.eq_of_val_eq
      simp [hs0]
    show (if s = 0#u32 then ok x else _) ⦃ y =>
      V y = V x / 2 ^ s.val ∧ (s.val = 0 → y = x) ⦄
    simp only [hcond2, ↓reduceIte]
    refine (WP.spec_ok _).mpr ⟨by simp [hs0], fun _ => rfl⟩
  · have hcond2 : s ≠ 0#u32 := by
      intro hc
      apply hs0
      have h2 := congrArg Std.UScalar.val hc
      simpa using h2
    show (if s = 0#u32 then ok x else _) ⦃ y =>
      V y = V x / 2 ^ s.val ∧ (s.val = 0 → y = x) ⦄
    simp only [hcond2, ↓reduceIte]
    have hi2_spec : (math.u256_math.NUM_WORDS - 1#usize)
        ⦃ i2 => i2.val = 3 ⦄ := by
      have _st_copy_spec := @copy_spec
      have _st_get_word_spec := @get_word_spec
      have _st_get_word_u128_spec := @get_word_u128_spec
      have _st_update_word_spec := @update_word_spec
      have _st_rev_range_next_spec := @rev_range_next_spec
      have _st_lo_u128_spec := @lo_u128_spec
      have _st_hi_u128_spec := @hi_u128_spec
      have _st_lo_spec := @lo_spec
      have _st_hi_spec := @hi_spec
      have _st_hi_lo_spec := @hi_lo_spec
      have _st_new_spec := @new_spec
      have _st_num_words_spec := @num_words_spec
      have _st_try_into_u128_spec := @try_into_u128_spec
      have _st_mulsub_spec := @mulsub_spec
      have _st_addback_spec := @addback_spec
      have _st_shift_right_loop0_spec := @shift_right_loop0_spec
      have _st_shift_left_loop1_spec := @shift_left_loop1_spec
      have _st_shift_right_loop1_spec := @shift_right_loop1_spec
      step*
      · show 1 ≤ math.u256_math.NUM_WORDS.val
        simp [num_words_const_val]
      · simp [i2_post, num_words_const_val]
    apply WP.spec_bind hi2_spec
    intro i2 hi2
    apply WP.spec_bind (shift_right_loop1_spec x s (by omega) hs
      ⟨0#usize, i2⟩ x
      (by simp) (by simp [hi2]) (fun i hi => by simp at hi)
      (fun i hi => rfl))
    intro result2 result2_post
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    step*
    refine ⟨?_, by omega⟩
    apply V_shift_right_of_words (by omega) hs
    · intro i hi
      have h1 : W { items := a } i = W result2 i := by
        simp [W, a_post, show i ≠ 3 by omega]
      rw [h1]
      exact result2_post.1 i hi
    · have h1 : W { items := a } 3 = i4.val := by
        simp [W, a_post, items_length]
      rw [h1, i4_post]
      have h2 : i3.val = W x 3 := by
        rw [i3_post, ← W_list result2 3 (by omega), result2_post.2]
      rw [h2]
      simp [Nat.shiftRight_eq_div_pow]

theorem single_div_spec (divisor dividend : U256) (nd : Nat)
    (hnd : nd ≤ 4) (hd0 : 0 < W divisor 0)
    (iter : core.iter.adapters.rev.Rev (core.ops.range.Range Std.Usize))
    (quotient : U256) (k : Std.U128)
    (hstart : iter.iter.start.val = 0) (hend : iter.iter.end.val ≤ nd)
    (hk : k.val < W divisor 0)
    (heq : seg dividend iter.iter.end.val (nd - iter.iter.end.val)
      = seg quotient iter.iter.end.val (nd - iter.iter.end.val) * W divisor 0
        + k.val)
    (hqlo : ∀ i, i < iter.iter.end.val → W quotient i = 0)
    (hqhi : ∀ i, nd ≤ i → i < 4 → W quotient i = 0) :
    math.u256_math.U256Muldiv.div_loop0 iter divisor dividend quotient k
      ⦃ r => seg dividend 0 nd = seg r.1 0 nd * W divisor 0 + r.2.val ∧
          r.2.val < W divisor 0 ∧
          (∀ i, nd ≤ i → i < 4 → W r.1 i = 0) ⦄ := by
  unfold math.u256_math.U256Muldiv.div_loop0
  apply loop.spec_decr_nat (fun st => st.1.iter.end.val)
    (fun st => st.1.iter.start.val = 0 ∧ st.1.iter.end.val ≤ nd ∧
      st.2.2.val < W divisor 0 ∧
      seg dividend st.1.iter.end.val (nd - st.1.iter.end.val)
        = seg st.2.1 st.1.iter.end.val (nd - st.1.iter.end.val)
            * W divisor 0 + st.2.2.val ∧
      (∀ i, i < st.1.iter.end.val → W st.2.1 i = 0) ∧
      ∀ i, nd ≤ i → i < 4 → W st.2.1 i = 0)
    _ _ _ ?_ ⟨hstart, hend, hk, heq, hqlo, hqhi⟩
  rintro ⟨it, q1, kold⟩ ⟨hs1, he1, hk1, heq1, hqlo1, hqhi1⟩
  dsimp only at hs1 he1 hk1 heq1 hqlo1 hqhi1
  unfold math.u256_math.U256Muldiv.div_loop0.body
  have _st_copy_spec := @copy_spec
  have _st_get_word_spec := @get_word_spec
  have _st_get_word_u128_spec := @get_word_u128_spec
  have _st_update_word_spec := @update_word_spec
  have _st_rev_range_next_spec := @rev_range_next_spec
  have _st_lo_u128_spec := @lo_u128_spec
  have _st_hi_u128_spec := @hi_u128_spec
  have _st_lo_spec := @lo_spec
  have _st_hi_spec := @hi_spec
  have _st_hi_lo_spec := @hi_lo_spec
  have _st_new_spec := @new_spec
  have _st_num_words_spec := @num_words_spec
  have _st_try_into_u128_spec := @try_into_u128_spec
  have _st_mulsub_spec := @mulsub_spec
  have _st_addback_spec := @addback_spec
  have _st_shift_right_loop0_spec := @shift_right_loop0_spec
  have _st_shift_left_loop1_spec := @shift_left_loop1_spec
  have _st_shift_right_loop1_spec := @shift_right_loop1_spec
  step*
  · have hend0 : it.iter.end.val = 0 := by
      by_contra hc
      have hlt : it.iter.start.val < it.iter.end.val := by omega
      simp [hlt] at o_post
      obtain ⟨j', hj', -⟩ := o_post
      simp_all
    refine ⟨?_, hk1, hqhi1⟩
    rw [hend0] at heq1
    simpa using heq1
  ·
    have hlt : it.iter.start.val < it.iter.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    obtain ⟨j', hj', hj'end, hstart1, hend1'⟩ := by
      simpa [hlt] using o_post
    have hjj : j = j' := by simp_all
    subst hjj
    have hd1 : d1.val = kold.val * B + W dividend j.val := by
      rw [d1_post, i_post,
        Nat.mod_eq_of_lt (by have h1 := W_lt divisor 0; omega), i1_post]
    have hq_lt : q.val < B := by
      rw [q_post, d2_post, hd1]
      apply Nat.div_lt_of_lt_mul
      have h1 := W_lt dividend j.val
      have e : B * W divisor 0 = W divisor 0 * B := by ring
      have h2 : kold.val * B ≤ (W divisor 0 - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have h3 : (W divisor 0 - 1) * B = W divisor 0 * B - B := by
        rw [Nat.sub_mul, one_mul]
      have h4 : B ≤ W divisor 0 * B :=
        Nat.le_mul_of_pos_left B hd0
      omega
    rw [d2_post]
    exact le_U128_max_of_mul_lt_B (W_lt divisor 0) hq_lt
  ·
    have hlt : it.iter.start.val < it.iter.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    obtain ⟨j', hj', hj'end, hstart1, hend1'⟩ := by
      simpa [hlt] using o_post
    have hjj : j = j' := by simp_all
    subst hjj
    have hd1 : d1.val = kold.val * B + W dividend j.val := by
      rw [d1_post, i_post,
        Nat.mod_eq_of_lt (by have h1 := W_lt divisor 0; omega), i1_post]
    have hq_lt : q.val < B := by
      rw [q_post, d2_post, hd1]
      apply Nat.div_lt_of_lt_mul
      have h1 := W_lt dividend j.val
      have e : B * W divisor 0 = W divisor 0 * B := by ring
      have h2 : kold.val * B ≤ (W divisor 0 - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have h3 : (W divisor 0 - 1) * B = W divisor 0 * B - B := by
        rw [Nat.sub_mul, one_mul]
      have h4 : B ≤ W divisor 0 * B :=
        Nat.le_mul_of_pos_left B hd0
      omega
    rw [i2_post, d2_post, q_post, d2_post, Nat.mul_comm]
    exact Nat.div_mul_le_self _ _
  ·
    have hlt : it.iter.start.val < it.iter.end.val := by
      by_contra hc
      simp [hc] at o_post
      simp_all
    obtain ⟨j', hj', hj'end, hstart1, hend1'⟩ := by
      simpa [hlt] using o_post
    have hjj : j = j' := by simp_all
    subst hjj
    have hd1 : d1.val = kold.val * B + W dividend j.val := by
      rw [d1_post, i_post,
        Nat.mod_eq_of_lt (by have h1 := W_lt divisor 0; omega), i1_post]
    have hq_lt : q.val < B := by
      rw [q_post, d2_post, hd1]
      apply Nat.div_lt_of_lt_mul
      have h1 := W_lt dividend j.val
      have e : B * W divisor 0 = W divisor 0 * B := by ring
      have h2 : kold.val * B ≤ (W divisor 0 - 1) * B :=
        Nat.mul_le_mul_right B (by omega)
      have h3 : (W divisor 0 - 1) * B = W divisor 0 * B - B := by
        rw [Nat.sub_mul, one_mul]
      have h4 : B ≤ W divisor 0 * B :=
        Nat.le_mul_of_pos_left B hd0
      omega
    have hknext : k1.val = d1.val - W divisor 0 * q.val := by
      rw [k1_post, i2_post, d2_post]
    have hstart2 : iter1.iter.start.val = 0 := by
      have h := congrArg (fun x : Std.Usize => x.val) hstart1
      omega
    have hend2 : iter1.iter.end.val = j.val := by omega
    refine ⟨hstart2, by omega, ?_, ?_, ?_, ?_, by omega⟩
    · rw [hknext, q_post, d2_post]
      have hmod := Nat.mod_lt d1.val hd0
      have hdiv := Nat.div_add_mod d1.val (W divisor 0)
      have hle : W divisor 0 * (d1.val / W divisor 0) ≤ d1.val :=
        Nat.mul_div_le _ _
      omega
    · have hsegD : seg dividend j.val (nd - j.val)
          = W dividend j.val
            + B * seg dividend (j.val + 1) (nd - (j.val + 1)) := by
        have e : nd - j.val = (nd - (j.val + 1)) + 1 := by omega
        conv_lhs => rw [e]
        exact seg_front dividend j.val (nd - (j.val + 1))
      have hsegQ : seg quotient1 j.val (nd - j.val)
          = q.val + B * seg q1 (j.val + 1) (nd - (j.val + 1)) := by
        have e : nd - j.val = (nd - (j.val + 1)) + 1 := by omega
        conv_lhs => rw [e]
        rw [seg_front]
        have hcong : seg quotient1 (j.val + 1) (nd - (j.val + 1))
            = seg q1 (j.val + 1) (nd - (j.val + 1)) := by
          apply seg_congr
          intro t ht
          apply quotient1_post1
          omega
        rw [hcong]
        congr 1
        rw [quotient1_post, i3_post, Nat.mod_eq_of_lt hq_lt]
      rw [hend2, hsegD, hsegQ, hknext, hd1]
      have heq2 : seg dividend (j.val + 1) (nd - (j.val + 1))
          = seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0
            + kold.val := by
        have h1 := heq1
        rw [show it.iter.end.val = j.val + 1 by omega] at h1
        exact h1
      have hle : W divisor 0 * q.val ≤ kold.val * B + W dividend j.val := by
        rw [← hd1, q_post, d2_post]
        exact Nat.mul_div_le _ _
      have hB : B * seg dividend (j.val + 1) (nd - (j.val + 1))
          = B * (seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0
            + kold.val) := by
        rw [heq2]
      have hB2 : (B * seg q1 (j.val + 1) (nd - (j.val + 1))) * W divisor 0
          = B * (seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0) := by
        ring
      have hkB : kold.val * B = B * kold.val := by ring
      have hExpand : (q.val + B * seg q1 (j.val + 1) (nd - (j.val + 1)))
            * W divisor 0
          = W divisor 0 * q.val
            + B * (seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0) := by
        ring
      have hB3 : B * (seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0
            + kold.val)
          = B * (seg q1 (j.val + 1) (nd - (j.val + 1)) * W divisor 0)
            + B * kold.val := by
        ring
      omega
    · intro i hi
      have h1 : W quotient1 i = W q1 i := by
        apply quotient1_post1
        omega
      rw [h1]
      exact hqlo1 i (by omega)
    · intro i hi1 hi2
      have h1 : W quotient1 i = W q1 i := by
        apply quotient1_post1
        omega
      rw [h1]
      exact hqhi1 i hi1 hi2
theorem add_ok_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x + y = Result.ok z) : z.val = x.val + y.val := by
  have h2 := Std.UScalar.add_equiv x y
  rw [h] at h2
  simp only [Result.ok, Result.match] at h2
  exact h2.2.1

theorem sub_ok_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x - y = Result.ok z) : z.val = x.val - y.val ∧ y.val ≤ x.val := by
  have h2 := Std.UScalar.sub_equiv x y
  rw [h] at h2
  simp only [Result.ok, Result.match] at h2
  obtain ⟨h21, h22, -⟩ := h2
  constructor <;> omega

theorem mul_ok_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (h : x * y = Result.ok z) : z.val = x.val * y.val := by
  have h2 := Std.UScalar.mul_equiv x y
  have h' : Std.UScalar.mul x y = Result.ok z := h
  rw [h'] at h2
  simp only [Result.ok, Result.match] at h2
  exact h2.2.1

theorem div_ok_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (hy : y.val ≠ 0) (h : x / y = Result.ok z) : z.val = x.val / y.val := by
  obtain ⟨z', hz', hv⟩ := Std.UScalar.div_spec x hy
  rw [h] at hz'
  have hz'' := ok_inj hz'
  subst hz''
  exact hv

theorem rem_ok_val {ty : Std.UScalarTy} {x y z : Std.UScalar ty}
    (hy : y.val ≠ 0) (h : x % y = Result.ok z) : z.val = x.val % y.val := by
  have h2 := spec_to_ok (Std.UScalar.rem_spec x hy) h
  exact h2

theorem shr_ok_val {x : Std.U64} {y : Std.U32} {z : Std.U64}
    (hy : y.val < 64) (h : x >>> y = Result.ok z) :
    z.val = x.val / 2 ^ y.val := by
  have hspec : (x >>> y) ⦃ r => r.val = x.val / 2 ^ y.val ⦄ := by
    have _st_copy_spec := @copy_spec
    have _st_get_word_spec := @get_word_spec
    have _st_get_word_u128_spec := @get_word_u128_spec
    have _st_update_word_spec := @update_word_spec
    have _st_rev_range_next_spec := @rev_range_next_spec
    have _st_lo_u128_spec := @lo_u128_spec
    have _st_hi_u128_spec := @hi_u128_spec
    have _st_lo_spec := @lo_spec
    have _st_hi_spec := @hi_spec
    have _st_hi_lo_spec := @hi_lo_spec
    have _st_new_spec := @new_spec
    have _st_num_words_spec := @num_words_spec
    have _st_try_into_u128_spec := @try_into_u128_spec
    have _st_mulsub_spec := @mulsub_spec
    have _st_addback_spec := @addback_spec
    have _st_shift_right_loop0_spec := @shift_right_loop0_spec
    have _st_shift_left_loop1_spec := @shift_left_loop1_spec
    have _st_shift_right_loop1_spec := @shift_right_loop1_spec
    have _st_single_div_spec := @single_div_spec
    step*
    try simp only [Nat.shiftRight_eq_div_pow]
  have h2 := spec_to_ok hspec h
  exact h2

theorem get_word_u128_ok_lt {x : U256} {i : Std.Usize} {r : Std.U128}
    (h : math.u256_math.U256Muldiv.get_word_u128 x i = Result.ok r) :
    i.val < 4 := by
  by_contra hc
  push Not at hc
  unfold math.u256_math.U256Muldiv.get_word_u128 at h
  obtain ⟨a, ha, -⟩ := bind_ok_inv h
  unfold Std.Array.index_usize at ha
  have hlen : x.items.val.length = 4 := items_length x
  simp [hlen, hc] at ha

theorem decomp_seg {R : U256} {c j nv : Nat} (hj : j + nv ≤ 4)
    (habove : ∀ i, j + nv < i → i < 4 → W R i = 0)
    (hcarry : j + nv < 4 → c = 0) :
    c * B ^ 4 + V R = seg R 0 j + B ^ j *
      (seg R j nv + (if j + nv = 4 then c else W R (j + nv)) * B ^ nv) := by
  by_cases hhead : j + nv = 4
  · rw [if_pos hhead]
    have hV : V R = seg R 0 j + B ^ j * seg R j nv := by
      rw [V_eq_seg]
      have e : (4 : Nat) = j + nv := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      simp only [zero_add]
    rw [hV]
    have hpow : B ^ 4 = B ^ j * B ^ nv := by
      rw [← pow_add, hhead]
    rw [hpow]
    ring
  · rw [if_neg hhead]
    have hc : c = 0 := hcarry (by omega)
    subst hc
    simp only [zero_mul, zero_add]
    have hV : V R = seg R 0 j + B ^ j * seg R j (4 - j) := by
      rw [V_eq_seg]
      have e : (4 : Nat) = j + (4 - j) := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      simp only [zero_add]
    rw [hV]
    congr 1
    have hseg : seg R j (4 - j)
        = seg R j nv + B ^ nv * seg R (j + nv) (4 - j - nv) := by
      have e : 4 - j = nv + (4 - j - nv) := by omega
      conv_lhs => rw [e]
      rw [seg_split]
    rw [hseg]
    have hfront : seg R (j + nv) (4 - j - nv) = W R (j + nv) := by
      have e : 4 - j - nv = (4 - j - nv - 1) + 1 := by omega
      conv_lhs => rw [e]
      rw [seg_front]
      have hz : seg R (j + nv + 1) (4 - j - nv - 1) = 0 := by
        apply seg_eq_zero
        intro t ht
        apply habove <;> omega
      simp [hz]
    rw [hfront]
    ring

theorem V_eq_seg_of_zero_above' {D : U256} {nv : Nat} (hnv : nv ≤ 4)
    (hzero : ∀ i, nv ≤ i → i < 4 → W D i = 0) :
    V D = seg D 0 nv :=
  V_eq_seg_of_zero_above hnv hzero


theorem div_loop_partial (index nvUs : Std.Usize) (R : U256) (c : Std.U64)
    (D Q : U256)
    (hnv : 2 ≤ nvUs.val) (hj : index.val + nvUs.val ≤ 4)
    (hDzero : ∀ i, nvUs.val ≤ i → i < 4 → W D i = 0)
    (hDtop : B ≤ 2 * W D (nvUs.val - 1))
    (habove : ∀ i, index.val + nvUs.val < i → i < 4 → W R i = 0)
    (hcarry : index.val + nvUs.val < 4 → c.val = 0)
    (hSlt : seg R index.val nvUs.val +
        (if index.val + nvUs.val = 4 then c.val
         else W R (index.val + nvUs.val)) * B ^ nvUs.val < V D * B)
    (result : (U256 × U256) × Std.U64)
    (h : math.u256_math.div_loop index nvUs R c D Q = Result.ok result) :
    ∃ digit rem : Nat, digit < B ∧ rem < V D ∧
      seg R index.val nvUs.val +
          (if index.val + nvUs.val = 4 then c.val
           else W R (index.val + nvUs.val)) * B ^ nvUs.val
        = digit * V D + rem ∧
      W result.1.1 index.val = digit ∧
      (∀ i, i ≠ index.val → W result.1.1 i = W Q i) ∧
      (∀ i, i < index.val ∨ index.val + nvUs.val < i →
        W result.1.2 i = W R i) ∧
      (∀ i, index.val + nvUs.val ≤ i → i < 4 → W result.1.2 i = 0) ∧
      result.2.val = 0 ∧
      result.2.val * B ^ 4 + V result.1.2
        = seg R 0 index.val + B ^ index.val * rem := by
  -- abbreviations for the arithmetic
  set j := index.val with hjdef
  set nv := nvUs.val with hnvdef
  set top := (if j + nv = 4 then c.val else W R (j + nv)) with htopdef
  set S := seg R j nv + top * B ^ nv with hSdef
  set vt := W D (nv - 1) with hvtdef
  set vt2 := W D (nv - 2) with hvt2def
  set P := B ^ (nv - 2) with hPdef
  set slow := seg R j (nv - 2) with hslowdef
  set s2 := W R (j + nv - 2) with hs2def
  have hB : 2 ≤ B := B_ge
  have htop_lt : top < B := by
    rw [htopdef]
    by_cases hh : j + nv = 4 <;> simp [hh, W_lt]
    have := c.hBounds
    simp [B] at this ⊢
    omega
  have hVDseg : V D = seg D 0 nv :=
    V_eq_seg_of_zero_above' (by omega) hDzero
  have hpow_nv : B ^ nv = P * B ^ 2 := by
    rw [hPdef, ← pow_add]
    congr 1
    omega
  have hpow_nv1 : B ^ (nv - 1) = P * B := by
    have e : nv - 1 = (nv - 2) + 1 := by omega
    conv_lhs => rw [e]
    rw [pow_add, pow_one, hPdef]
  have hPpos : 0 < P := by positivity
  have hVDlo : P * (vt * B + vt2) ≤ V D := by
    rw [hVDseg]
    have hsplit : seg D 0 nv = seg D 0 (nv - 2)
        + B ^ (nv - 2) * seg D (nv - 2) 2 := by
      have e : nv = (nv - 2) + 2 := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      simp
    rw [hsplit]
    have hseg2 : seg D (nv - 2) 2 = vt2 + B * vt := by
      have e1 : nv - 2 + 1 = nv - 1 := by omega
      simp [seg, Finset.sum_range_succ, hvtdef, hvt2def, e1]
      ring
    rw [hseg2]
    have h1 : P * (vt * B + vt2) = B ^ (nv - 2) * (vt2 + B * vt) := by
      rw [hPdef]; ring
    omega
  have hVDhi : V D < P * (vt * B + vt2 + 1) := by
    rw [hVDseg]
    have hsplit : seg D 0 nv = seg D 0 (nv - 2)
        + B ^ (nv - 2) * seg D (nv - 2) 2 := by
      have e : nv = (nv - 2) + 2 := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      simp
    rw [hsplit]
    have hseg2 : seg D (nv - 2) 2 = vt2 + B * vt := by
      have e1 : nv - 2 + 1 = nv - 1 := by omega
      simp [seg, Finset.sum_range_succ, hvtdef, hvt2def, e1]
      ring
    rw [hseg2]
    have hlow : seg D 0 (nv - 2) < P := seg_lt D 0 (nv - 2)
    have h1 : P * (vt * B + vt2 + 1)
        = B ^ (nv - 2) * (vt2 + B * vt) + P := by
      rw [hPdef]; ring
    omega
  have hVDpos : 0 < V D := by
    have h1 : 0 < P * (vt * B + vt2) := by
      apply Nat.mul_pos hPpos
      have : 0 < vt := by omega
      positivity
    omega
  have hSdecomp : S = P * ((top * B + W R (j + nv - 1)) * B + s2) + slow := by
    rw [hSdef]
    have hsplit : seg R j nv = slow + B ^ (nv - 2) * seg R (j + nv - 2) 2 := by
      have e : nv = (nv - 2) + 2 := by omega
      conv_lhs => rw [e]
      rw [seg_split]
      have e2 : j + (nv - 2) = j + nv - 2 := by omega
      rw [e2, hslowdef]
    rw [hsplit, hpow_nv]
    have hseg2 : seg R (j + nv - 2) 2 = s2 + B * W R (j + nv - 1) := by
      have e1 : j + nv - 2 + 1 = j + nv - 1 := by omega
      simp [seg, Finset.sum_range_succ, hs2def, e1]
      ring
    rw [hseg2, hPdef]
    ring
  have hslow_lt : slow < P := seg_lt R j (nv - 2)
  set q := S / V D with hqdef
  have hqV : q * V D ≤ S := Nat.div_mul_le_self S (V D)
  have hSltq : S < (q + 1) * V D := by
    have h1 := Nat.div_add_mod S (V D)
    have h2 : S % V D < V D := Nat.mod_lt _ hVDpos
    have e : (q + 1) * V D = q * V D + V D := by ring
    have e2 : q * V D = V D * (S / V D) := by rw [hqdef]; ring
    omega
  have hqB : q < B := by
    rw [hqdef]
    apply Nat.div_lt_of_lt_mul
    have e : B * V D = V D * B := by ring
    omega
  have hd0bound : top * B + W R (j + nv - 1) < vt * B + B := by
    by_contra hc
    push Not at hc
    have h1 : P * ((vt * B + B) * B) ≤ P * ((top * B + W R (j + nv - 1)) * B + s2) := by
      apply Nat.mul_le_mul_left
      have hle : (vt * B + B) * B ≤ (top * B + W R (j + nv - 1)) * B :=
        Nat.mul_le_mul_right B hc
      omega
    have h2 : P * (vt * B + vt2 + 1) * B ≤ P * ((vt * B + B) * B) := by
      have hvt2lt : vt2 < B := W_lt D _
      have hle : (vt * B + vt2 + 1) * B ≤ (vt * B + B) * B :=
        Nat.mul_le_mul_right B (by omega)
      have h3 : P * (vt * B + vt2 + 1) * B
          = P * ((vt * B + vt2 + 1) * B) := by ring
      rw [h3]
      exact Nat.mul_le_mul_left P hle
    have h3 : V D * B < P * (vt * B + vt2 + 1) * B :=
      Nat.mul_lt_mul_of_lt_of_le hVDhi (le_refl B) (by omega)
    omega
  -- invert the program
  unfold math.u256_math.div_loop at h
  obtain ⟨i, hi, hrest1⟩ := bind_ok_inv h
  try dsimp only at hrest1
  have hi_val : i.val = j + nv := by
    have := add_ok_val hi
    omega
  obtain ⟨div_hi, hdiv_hi, hrest2⟩ := bind_ok_inv hrest1
  try dsimp only at hrest2
  have hdiv_hi_val : div_hi.val = top := by
    by_cases hh : j + nv = 4
    · have hcond : i = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hi_val, hh, num_words_const_val]
      rw [if_pos hcond] at hdiv_hi
      have h1 := ok_inj hdiv_hi
      subst h1
      simp [htopdef, hh]
    · have hcond : i ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hh
        have := congrArg Std.UScalar.val hc
        simp [hi_val, num_words_const_val] at this
        omega
      rw [if_neg hcond] at hdiv_hi
      have := spec_to_ok (get_word_spec R i (by omega)) hdiv_hi
      simp [htopdef, hh, hi_val, this]
  obtain ⟨i1, hi1, hrest3⟩ := bind_ok_inv hrest2
  try dsimp only at hrest3
  have hi1_val : i1.val = j + nv - 1 := by
    have := (sub_ok_val hi1).1
    simp at this
    omega
  obtain ⟨i2, hi2, hrest4⟩ := bind_ok_inv hrest3
  try dsimp only at hrest4
  have hi2_val : i2.val = W R (j + nv - 1) := by
    have := spec_to_ok (get_word_spec R i1 (by omega)) hi2
    rwa [hi1_val] at this
  obtain ⟨d0, hd0, hrest5⟩ := bind_ok_inv hrest4
  try dsimp only at hrest5
  have hd0_val : d0.val = top * B + W R (j + nv - 1) := by
    have := spec_to_ok (hi_lo_spec div_hi i2) hd0
    rwa [hdiv_hi_val, hi2_val] at this
  obtain ⟨i3, hi3, hrest6⟩ := bind_ok_inv hrest5
  try dsimp only at hrest6
  have hi3_val : i3.val = nv - 1 := by
    have := (sub_ok_val hi3).1
    simp at this
    omega
  obtain ⟨d1, hd1, hrest7⟩ := bind_ok_inv hrest6
  try dsimp only at hrest7
  have hd1_val : d1.val = vt := by
    have := spec_to_ok (get_word_u128_spec D i3 (by omega)) hd1
    rwa [hi3_val] at this
  obtain ⟨qhat, hqhat, hrest8⟩ := bind_ok_inv hrest7
  try dsimp only at hrest8
  have hqhat_val : qhat.val = d0.val / vt := by
    have hvtpos : vt ≠ 0 := by omega
    have := div_ok_val (by rwa [hd1_val]) hqhat
    rwa [hd1_val] at this
  obtain ⟨i4, hi4, hrest9⟩ := bind_ok_inv hrest8
  try dsimp only at hrest9
  have hi4_val : i4.val = vt * qhat.val := by
    have := mul_ok_val hi4
    rwa [hd1_val] at this
  obtain ⟨rhat, hrhat, hrest10⟩ := bind_ok_inv hrest9
  try dsimp only at hrest10
  have hrhat_val : rhat.val = d0.val % vt := by
    have := (sub_ok_val hrhat).1
    rw [hi4_val, hqhat_val] at this
    have hdm := Nat.div_add_mod d0.val vt
    omega
  obtain ⟨i5, hi5, hrest11⟩ := bind_ok_inv hrest10
  try dsimp only at hrest11
  have hi5_val : i5.val = j + nv - 2 := by
    have := (sub_ok_val hi5).1
    simp at this
    omega
  obtain ⟨d0_2, hd0_2, hrest12⟩ := bind_ok_inv hrest11
  try dsimp only at hrest12
  have hd0_2_val : d0_2.val = s2 := by
    have := spec_to_ok (get_word_spec R i5 (by omega)) hd0_2
    rwa [hi5_val] at this
  obtain ⟨i6, hi6, hrest13⟩ := bind_ok_inv hrest12
  try dsimp only at hrest13
  have hi6_val : i6.val = nv - 2 := by
    have := (sub_ok_val hi6).1
    simp at this
    omega
  obtain ⟨d1_2, hd1_2, hrest14⟩ := bind_ok_inv hrest13
  try dsimp only at hrest14
  have hd1_2_val : d1_2.val = vt2 := by
    have := spec_to_ok (get_word_u128_spec D i6 (by omega)) hd1_2
    rwa [hi6_val] at this
  obtain ⟨i7, hi7, hrest15⟩ := bind_ok_inv hrest14
  try dsimp only at hrest15
  have hi7_val : i7.val = rhat.val := by
    have := spec_to_ok (lo_spec rhat) hi7
    rw [hrhat_val] at this
    have hlt : d0.val % vt < B := by
      have h1 : d0.val % vt < vt := Nat.mod_lt _ (by omega)
      have h2 : vt < B := W_lt D _
      omega
    rwa [Nat.mod_eq_of_lt hlt, ← hrhat_val] at this
  obtain ⟨cmp1, hcmp1, hrest16⟩ := bind_ok_inv hrest15
  try dsimp only at hrest16
  have hcmp1_val : cmp1.val = rhat.val * B + s2 := by
    have := spec_to_ok (hi_lo_spec i7 d0_2) hcmp1
    rwa [hi7_val, hd0_2_val] at this
  obtain ⟨cmp2, hcmp2, hrest17⟩ := bind_ok_inv hrest16
  try dsimp only at hrest17
  have hcmp2_val : cmp2.val = qhat.val * vt2 := by
    simp only [Std.lift] at hcmp2
    have h1 := ok_inj hcmp2
    subst h1
    simp [hd1_2_val, B]
    have hqle : qhat.val ≤ B + 1 := by
      rw [hqhat_val, hd0_val]
      exact qhat0_le hB hDtop (W_lt D _) (by omega)
    have hprod : qhat.val * vt2 < B * B := by
      have hvt2lt : vt2 < B := W_lt D _
      nlinarith [hqle, hvt2lt, hB]
    have hsize : Std.U128.size = B * B := by norm_num [B, Std.U128.size, Std.U128.numBits]
    rw [hsize]
    exact Nat.mod_eq_of_lt hprod
  obtain ⟨qhat1, hqhat1, hrest18⟩ := bind_ok_inv hrest17
  try dsimp only at hrest18
  have hcorr : qhat1.val < B ∧ q ≤ qhat1.val ∧ qhat1.val ≤ q + 1 := by
    apply spec_to_ok _ hqhat1
    apply correction_spec d1 d1_2 (s2 := s2)
      (d0 := top * B + W R (j + nv - 1)) (q := q) (S := S)
      (Vd := V D) (P := P) (slow := slow)
    · rwa [hd1_val]
    · rw [hd1_val]; exact W_lt D _
    · rw [hd1_2_val]; exact W_lt D _
    · exact W_lt R _
    · exact hPpos
    · rwa [hd1_val, hd1_2_val]
    · rwa [hd1_val, hd1_2_val]
    · exact hSdecomp
    · exact hslow_lt
    · exact hqV
    · exact hSltq
    · exact hVDpos
    · exact hqB
    · rwa [hd1_val]
    · rw [hqhat_val, hd0_val]
      exact qhat0_le hB hDtop (W_lt D _) (by omega)
    · rw [hrhat_val]
      have h1 : d0.val % vt < vt := Nat.mod_lt _ (by omega)
      have h2 : vt < B := W_lt D _
      omega
    · rw [hqhat_val, hrhat_val, hd1_val]
      have hdm := Nat.div_add_mod d0.val vt
      have e : vt * (d0.val / vt) = (d0.val / vt) * vt := by ring
      omega
    · exact hcmp1_val
    · rw [hcmp2_val, hd1_2_val]
    · rw [hqhat_val, hd0_val]
      apply q_le_qhat0 hB (by omega) (W_lt D _) (W_lt R _) hPpos
        hVDlo hSdecomp hslow_lt hqV
  obtain ⟨⟨dividend1, k⟩, hmulsub, hrest19⟩ := bind_ok_inv hrest18
  try dsimp only at hrest19
  have hmul : k.val < B ∧
      (seg R j nv : Int) - qhat1.val * seg D 0 nv
        = seg dividend1 j nv - k.val * B ^ nv ∧
      ∀ i, i < j ∨ j + nv ≤ i → W dividend1 i = W R i := by
    have hspec := mulsub_spec index R D qhat1 hcorr.1 nv (by omega)
      ⟨0#usize, nvUs⟩ R 0#u128
      (by simp) (by rfl) (by simp [B])
      (by simp [seg]) (by intro i _; rfl)
    have := spec_to_ok hspec hmulsub
    simpa using this
  obtain ⟨d_head, hd_head, hrest20⟩ := bind_ok_inv hrest19
  try dsimp only at hrest20
  have hd_head_val : d_head.val = top := by
    by_cases hh : j + nv = 4
    · have hcond : i = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hi_val, hh, num_words_const_val]
      rw [if_pos hcond] at hd_head
      have h1 := ok_inj hd_head
      subst h1
      simp [htopdef, hh, B]
    · have hcond : i ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hh
        have := congrArg Std.UScalar.val hc
        simp [hi_val, num_words_const_val] at this
        omega
      rw [if_neg hcond] at hd_head
      obtain ⟨i8, hi8, hd_headrest1⟩ := bind_ok_inv hd_head
      try dsimp only at hrest20
      have hi8_val : i8.val = j + nv := by
        have := add_ok_val hi8
        omega
      have := spec_to_ok (get_word_u128_spec dividend1 i8 (by omega)) hd_headrest1
      rw [hi8_val, hmul.2.2 (j + nv) (Or.inr (le_refl _))] at this
      simp [htopdef, hh, this]
  obtain ⟨t, ht, hrest21⟩ := bind_ok_inv hrest20
  try dsimp only at hrest21
  have ht_val : t.val = (top + (B * B - k.val)) % (B * B) := by
    simp only [Std.lift] at ht
    have h1 := ok_inj ht
    subst h1
    simp [hd_head_val, B, Std.U128.size, Std.U128.numBits]
  obtain ⟨⟨dividend2, c1⟩, hdiv2, hrest22⟩ := bind_ok_inv hrest21
  try dsimp only at hrest22
  -- properties of dividend2 / c1
  have hdiv2_out : ∀ i, i < j ∨ j + nv < i → W dividend2 i = W R i := by
    by_cases hh : j + nv = 4
    · have hcond : i = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hi_val, hh, num_words_const_val]
      rw [if_pos hcond] at hdiv2
      obtain ⟨c2, hc2, hdiv2rest1⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest1
      injection h1 with h2 h3
      subst h2
      intro i hi
      apply hmul.2.2
      omega
    · have hcond : i ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hh
        have := congrArg Std.UScalar.val hc
        simp [hi_val, num_words_const_val] at this
        omega
      rw [if_neg hcond] at hdiv2
      obtain ⟨i8, hi8, hdiv2rest2⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      obtain ⟨i9, hi9, hdiv2rest3⟩ := bind_ok_inv hdiv2rest2
      try dsimp only at hrest22
      obtain ⟨dividend3, hdividend3, hdiv2rest4⟩ := bind_ok_inv hdiv2rest3
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest4
      injection h1 with h2 h3
      subst h2
      have hi8_val : i8.val = j + nv := by
        have := add_ok_val hi8
        omega
      have hupd := spec_to_ok (update_word_spec dividend1 i8 (by omega) i9)
        hdividend3
      intro i hi
      rw [hupd.2.1 i (by omega)]
      apply hmul.2.2
      omega
  have hdiv2_seg : seg dividend2 j nv = seg dividend1 j nv := by
    by_cases hh : j + nv = 4
    · have hcond : i = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hi_val, hh, num_words_const_val]
      rw [if_pos hcond] at hdiv2
      obtain ⟨c2, hc2, hdiv2rest5⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest5
      injection h1 with h2 h3
      subst h2
      rfl
    · have hcond : i ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hh
        have := congrArg Std.UScalar.val hc
        simp [hi_val, num_words_const_val] at this
        omega
      rw [if_neg hcond] at hdiv2
      obtain ⟨i8, hi8, hdiv2rest6⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      obtain ⟨i9, hi9, hdiv2rest7⟩ := bind_ok_inv hdiv2rest6
      try dsimp only at hrest22
      obtain ⟨dividend3, hdividend3, hdiv2rest8⟩ := bind_ok_inv hdiv2rest7
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest8
      injection h1 with h2 h3
      subst h2
      have hi8_val : i8.val = j + nv := by
        have := add_ok_val hi8
        omega
      have hupd := spec_to_ok (update_word_spec dividend1 i8 (by omega) i9)
        hdividend3
      apply seg_congr
      intro t ht
      rw [hupd.2.1]
      omega
  have hc1_val : (j + nv = 4 → c1.val = t.val % B)
      ∧ (j + nv < 4 → c1 = c) := by
    constructor
    · intro hh
      have hcond : i = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hi_val, hh, num_words_const_val]
      rw [if_pos hcond] at hdiv2
      obtain ⟨c2, hc2, hdiv2rest9⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest9
      injection h1 with h2 h3
      subst h3
      have h2 := spec_to_ok (lo_spec t) hc2
      exact h2
    · intro hh
      have hcond : i ≠ math.u256_math.NUM_WORDS := by
        intro hc
        have := congrArg Std.UScalar.val hc
        simp [hi_val, num_words_const_val] at this
        omega
      rw [if_neg hcond] at hdiv2
      obtain ⟨i8, hi8, hdiv2rest10⟩ := bind_ok_inv hdiv2
      try dsimp only at hrest22
      obtain ⟨i9, hi9, hdiv2rest11⟩ := bind_ok_inv hdiv2rest10
      try dsimp only at hrest22
      obtain ⟨dividend3, hdividend3, hdiv2rest12⟩ := bind_ok_inv hdiv2rest11
      try dsimp only at hrest22
      have h1 := ok_inj hdiv2rest12
      injection h1 with h2 h3
      exact h3.symm
  have hdiv2_head : j + nv < 4 → W dividend2 (j + nv) = t.val % B := by
    intro hh
    have hcond : i ≠ math.u256_math.NUM_WORDS := by
      intro hc
      have := congrArg Std.UScalar.val hc
      simp [hi_val, num_words_const_val] at this
      omega
    rw [if_neg hcond] at hdiv2
    obtain ⟨i8, hi8, hdiv2rest13⟩ := bind_ok_inv hdiv2
    try dsimp only at hrest22
    obtain ⟨i9, hi9, hdiv2rest14⟩ := bind_ok_inv hdiv2rest13
    try dsimp only at hrest22
    obtain ⟨dividend3, hdividend3, hdiv2rest15⟩ := bind_ok_inv hdiv2rest14
    try dsimp only at hrest22
    have h1 := ok_inj hdiv2rest15
    injection h1 with h2 h3
    subst h2
    have hi8_val : i8.val = j + nv := by
      have := add_ok_val hi8
      omega
    have hupd := spec_to_ok (update_word_spec dividend1 i8 (by omega) i9)
      hdividend3
    have hi9_val : i9.val = t.val % B := by
      have h2 := spec_to_ok (lo_spec t) hi9
      exact h2
    rw [← hi8_val, hupd.1, hi9_val]
  -- key segment equation in Int
  have hkey : (seg dividend1 j nv : Int) + (top : Int) * B ^ nv
      - k.val * B ^ nv = S - qhat1.val * V D := by
    have h1 := hmul.2.1
    rw [← hVDseg] at h1
    have hS : (S : Int) = seg R j nv + top * B ^ nv := by
      rw [hSdef]; push_cast; ring
    push_cast
    push_cast at h1
    linarith [h1, hS]
  by_cases hborrow : k.val > top
  · -- borrow branch
    have hcond : k > d_head := by
      show d_head.val < k.val
      omega
    try dsimp only at hrest22
    simp only [hcond, ↓reduceIte] at hrest22
    obtain ⟨qhat2, hqhat2, hrest23⟩ := bind_ok_inv hrest22
    try dsimp only at hrest23
    have hqhat2_val : qhat2.val = qhat1.val - 1 := (sub_ok_val hqhat2).1
    obtain ⟨⟨dividend3, k1⟩, hadd, hrest24⟩ := bind_ok_inv hrest23
    try dsimp only at hrest24
    have hadd_post : k1.val ≤ 1 ∧
        seg dividend3 j nv + k1.val * B ^ nv
          = seg dividend2 j nv + seg D 0 nv ∧
        ∀ i, i < j ∨ j + nv ≤ i → W dividend3 i = W dividend2 i := by
      have hspec := addback_spec index dividend2 D nv (by omega)
        ⟨0#usize, nvUs⟩ dividend2 0#u128 t
        (by simp) (by rfl) (by simp) (by simp [seg])
        (by intro i _; rfl)
      have := spec_to_ok hspec hadd
      simpa using this
    obtain ⟨i8, hi8, hrest25⟩ := bind_ok_inv hrest24
    try dsimp only at hrest25
    have hi8_val : i8.val = j + nv := by
      have := add_ok_val hi8
      omega
    obtain ⟨i9, hi9, hrest26⟩ := bind_ok_inv hrest25
    try dsimp only at hrest26
    have hhead_lt : j + nv < 4 := by
      have := get_word_u128_ok_lt hi9
      omega
    have hi9_val : i9.val = W dividend3 (j + nv) := by
      have := spec_to_ok (get_word_u128_spec dividend3 i8 (by omega)) hi9
      rwa [hi8_val] at this
    obtain ⟨i10, hi10, hrest27⟩ := bind_ok_inv hrest26
    try dsimp only at hrest27
    obtain ⟨new_carry, hnew_carry, hrest28⟩ := bind_ok_inv hrest27
    try dsimp only at hrest28
    obtain ⟨⟨dividend4, c2⟩, hdiv4, hrest29⟩ := bind_ok_inv hrest28
    try dsimp only at hrest29
    have hcond2 : i ≠ math.u256_math.NUM_WORDS := by
      intro hc
      have := congrArg Std.UScalar.val hc
      simp [hi_val, num_words_const_val] at this
      omega
    rw [if_neg hcond2] at hdiv4
    obtain ⟨i11, hi11, hdiv4⟩ := bind_ok_inv hdiv4
    try dsimp only at hrest29
    obtain ⟨i12, hi12, hdiv4⟩ := bind_ok_inv hdiv4
    try dsimp only at hrest29
    obtain ⟨i13, hi13, hdiv4⟩ := bind_ok_inv hdiv4
    try dsimp only at hrest29
    obtain ⟨dividend5, hdividend5, hdiv4⟩ := bind_ok_inv hdiv4
    try dsimp only at hrest29
    have h1 := ok_inj hdiv4
    injection h1 with h2 h3
    subst h2
    obtain ⟨i14, hi14, hrest30⟩ := bind_ok_inv hrest29
    try dsimp only at hrest30
    obtain ⟨quotient1, hquotient1, hrest31⟩ := bind_ok_inv hrest30
    try dsimp only at hrest31
    have hres := ok_inj hrest31
    subst hres
    -- arithmetic: qhat1 = q+1, k-top=1, k1=1, seg dividend3 = S-q*VD
    have hqhat1_eq : qhat1.val = q + 1 := by
      by_contra hc
      have hqe : qhat1.val = q := by omega
      have hrem : S - q * V D < V D := by
        have h1 : S < (q + 1) * V D := hSltq
        have e : (q + 1) * V D = q * V D + V D := by ring
        omega
      have hseg_lt : seg dividend1 j nv < B ^ nv := seg_lt _ _ _
      have hVD_lt : V D < B ^ nv := by
        rw [hVDseg]; exact seg_lt D 0 nv
      have hkey2 : (seg dividend1 j nv : Int)
          = (S - q * V D : Nat) + (k.val - top) * B ^ nv := by
        rw [hqe] at hkey
        have h1 : (S : Int) - q * V D = ((S - q * V D : Nat) : Int) := by
          simp only [Int.ofNat_sub hqV, Nat.cast_mul]
        push_cast
        push_cast at hkey
        have hkgt : (top : Int) < k.val := by exact_mod_cast hborrow
        have h2 : ((k.val - top : Nat) : Int) = k.val - top := by
          simp only [Int.ofNat_sub (by omega : top ≤ k.val)]
        linarith [hkey, h1, h2]
      have hge : B ^ nv ≤ seg dividend1 j nv := by
        have hnat : seg dividend1 j nv
            = (S - q * V D) + (k.val - top) * B ^ nv := by
          apply Int.ofNat.inj
          show ((seg dividend1 j nv : Nat) : Int)
            = ((S - q * V D + (k.val - top) * B ^ nv : Nat) : Int)
          push_cast
          rw [Int.ofNat_sub (by omega : top ≤ k.val)]
          push_cast at hkey2
          exact hkey2
        have hkt : 1 ≤ k.val - top := by omega
        have hmul2 : B ^ nv ≤ (k.val - top) * B ^ nv :=
          Nat.le_mul_of_pos_left _ hkt
        omega
      omega
    have hrem_eq : S = q * V D + (S - q * V D) := by omega
    have hrem_lt : S - q * V D < V D := by
      have e : (q + 1) * V D = q * V D + V D := by ring
      omega
    have hseg3_eq : seg dividend3 j nv + k1.val * B ^ nv
        = (S - q * V D) + (k.val - top) * B ^ nv := by
      have h1 := hadd_post.2.1
      rw [hdiv2_seg, ← hVDseg] at h1
      have hkey2 : (seg dividend1 j nv : Int) + V D
          = (S - q * V D : Nat) + (k.val - top) * B ^ nv := by
        rw [hqhat1_eq] at hkey
        have h2 : (S : Int) - (q + 1) * V D + V D
            = ((S - q * V D : Nat) : Int) := by
          simp only [Int.ofNat_sub hqV, Nat.cast_mul]
          ring
        have h3 : ((k.val - top : Nat) : Int) = k.val - top := by
          simp only [Int.ofNat_sub (by omega : top ≤ k.val)]
        push_cast
        push_cast at hkey
        linarith [hkey, h2, h3]
      have h4 : seg dividend1 j nv + V D
          = (S - q * V D) + (k.val - top) * B ^ nv := by
        apply Int.ofNat.inj
        show ((seg dividend1 j nv + V D : Nat) : Int)
          = ((S - q * V D + (k.val - top) * B ^ nv : Nat) : Int)
        push_cast
        rw [Int.ofNat_sub (by omega : top ≤ k.val)]
        push_cast at hkey2
        exact hkey2
      rw [h1]
      exact h4
    have hseg3_lt : seg dividend3 j nv < B ^ nv := seg_lt _ _ _
    have hrem_lt2 : S - q * V D < B ^ nv := by
      have hVD_lt : V D < B ^ nv := by
        rw [hVDseg]; exact seg_lt D 0 nv
      omega
    have hk1mul : k1.val * B ^ nv ≤ B ^ nv := by
      calc k1.val * B ^ nv ≤ 1 * B ^ nv :=
            Nat.mul_le_mul_right _ hadd_post.1
      _ = B ^ nv := one_mul _
    have hkt_eq : k.val - top = 1 := by
      by_contra hc
      have hkt2 : 2 ≤ k.val - top := by omega
      have hmul2 : 2 * B ^ nv ≤ (k.val - top) * B ^ nv :=
        Nat.mul_le_mul_right _ hkt2
      omega
    have hkt1 : k.val - top = 1 ∧ k1.val = 1
        ∧ seg dividend3 j nv = S - q * V D := by
      rw [hkt_eq] at hseg3_eq
      simp at hseg3_eq
      by_cases hk1 : k1.val = 0
      · rw [hk1] at hseg3_eq
        simp at hseg3_eq
        omega
      · have hk1eq : k1.val = 1 := by omega
        rw [hk1eq] at hseg3_eq
        simp at hseg3_eq
        exact ⟨hkt_eq, hk1eq, by omega⟩
    -- final head word
    have hhead2 : W dividend2 (j + nv) = B - 1 := by
      rw [hdiv2_head hhead_lt, ht_val]
      have hk_eq : k.val = top + 1 := by omega
      rw [hk_eq]
      have h1 : (top + (B * B - (top + 1))) % (B * B) = B * B - 1 := by
        have htopB : top < B := htop_lt
        have hBB : B ≤ B * B := by
          calc B = B * 1 := by ring
          _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [h1]
      have h2 : (B * B - 1) % B = B - 1 := by
        have h3 : B * B - 1 = (B - 1) * B + (B - 1) := by
          cases B with
          | zero => omega
          | succ n => simp [Nat.succ_mul, Nat.mul_succ]
        simp [h3, Nat.add_mod, Nat.mod_eq_of_lt (by omega : B - 1 < B)]
      exact h2
    have hhead3 : W dividend3 (j + nv) = B - 1 := by
      rw [hadd_post.2.2 (j + nv) (Or.inr (le_refl _)), hhead2]
    have hupd5 := spec_to_ok (update_word_spec dividend3 i8 (by omega) i13)
      hdividend5
    have hi13_val : i13.val = 0 := by
      have hi11_val : i11.val = W dividend3 (j + nv) := by
        have := spec_to_ok (get_word_u128_spec dividend3 i8 (by omega)) hi11
        rwa [hi8_val] at this
      have hi12_val : i12.val = (B - 1 + 1) % (B * B) := by
        simp only [Std.lift] at hi12
        have h1 := ok_inj hi12
        subst h1
        simp [hi11_val, hhead3, hkt1.2.1, B, Std.U128.size, Std.U128.numBits]
      have := spec_to_ok (lo_spec i12) hi13
      rw [hi12_val] at this
      have hBB : B < B * B := by
        have h1 : B * 1 < B * B :=
          (Nat.mul_lt_mul_left B_pos).mpr (by omega)
        simpa using h1
      simp [Nat.mod_eq_of_lt hBB] at this
      have hB1 : B - 1 + 1 = B := by omega
      rw [hB1, Nat.mod_self] at this
      exact this
    have hquot := spec_to_ok (update_word_spec Q index (by omega) i14)
      hquotient1
    have hi14_val : i14.val = q := by
      have := spec_to_ok (lo_spec qhat2) hi14
      rw [hqhat2_val, hqhat1_eq] at this
      simp [Nat.mod_eq_of_lt hqB] at this
      omega
    refine ⟨q, S - q * V D, hqB, hrem_lt, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact hrem_eq
    · rw [hquot.1, hi14_val]
    · intro i hi
      exact hquot.2.1 i hi
    · intro i hi
      rw [hupd5.2.1 i (by omega), hadd_post.2.2 i (by omega)]
      exact hdiv2_out i hi
    · intro i hi1 hi2
      by_cases hie : i = j + nv
      · subst hie
        rw [← hi8_val, hupd5.1, hi13_val]
      · rw [hupd5.2.1 i (by omega), hadd_post.2.2 i (by omega)]
        exact (hdiv2_out i (Or.inr (by omega))).trans
          (habove i (by omega) hi2)
    · rw [← h3, hc1_val.2 hhead_lt]
      exact hcarry hhead_lt
    · have hseg5 : seg dividend5 j nv = S - q * V D := by
        have hcong : seg dividend5 j nv = seg dividend3 j nv := by
          apply seg_congr
          intro t ht
          rw [hupd5.2.1]
          omega
        rw [hcong, hkt1.2.2]
      have hlow : seg dividend5 0 j = seg R 0 j := by
        apply seg_congr
        intro t ht
        simp only [zero_add]
        rw [hupd5.2.1 t (by omega), hadd_post.2.2 t (by omega)]
        exact hdiv2_out t (Or.inl (by omega))
      have hc2 : c2.val = 0 := by
        rw [← h3, hc1_val.2 hhead_lt]
        exact hcarry hhead_lt
      have hdecomp := decomp_seg (R := dividend5) (c := c2.val)
        (j := j) (nv := nv) hj
        (fun i hi1 hi2 => by
          by_cases hie : i = j + nv
          · subst hie
            rw [← hi8_val, hupd5.1, hi13_val]
          · rw [hupd5.2.1 i (by omega), hadd_post.2.2 i (by omega)]
            exact (hdiv2_out i (Or.inr (by omega))).trans
              (habove i hi1 hi2))
        (fun _ => hc2)
      have hhead5 : W dividend5 (j + nv) = 0 := by
        rw [← hi8_val, hupd5.1, hi13_val]
      rw [hdecomp, hlow, hseg5]
      by_cases hh : j + nv = 4 <;> simp [hh, hc2, hhead5]
  · -- non-borrow branch
    have hcond : ¬ k > d_head := by
      show ¬ d_head.val < k.val
      omega
    try dsimp only at hrest22
    simp only [hcond, ↓reduceIte] at hrest22
    obtain ⟨i8, hi8, hrest32⟩ := bind_ok_inv hrest22
    try dsimp only at hrest32
    obtain ⟨quotient1, hquotient1, hrest33⟩ := bind_ok_inv hrest32
    try dsimp only at hrest33
    have hres := ok_inj hrest33
    subst hres
    have hqhat1_eq : qhat1.val = q := by
      by_contra hc
      have hqe : qhat1.val = q + 1 := by omega
      have hseg_lt : seg dividend1 j nv < B ^ nv := seg_lt _ _ _
      have hrem_lt : S - q * V D < V D := by
        have e : (q + 1) * V D = q * V D + V D := by ring
        omega
      rw [hqe] at hkey
      have h1 : (S : Int) - (q + 1) * V D
          = ((S - q * V D : Nat) : Int) - V D := by
        simp only [Int.ofNat_sub hqV, Nat.cast_mul]
        ring
      push_cast at hkey
      have htopk : (top : Int) ≥ k.val := by exact_mod_cast (by omega : k.val ≤ top)
      have hpos : (0 : Int) < B ^ nv := by positivity
      have hprod : (k.val : Int) * B ^ nv ≤ top * B ^ nv :=
        mul_le_mul_of_nonneg_right htopk (le_of_lt hpos)
      have hseg0 : (0 : Int) ≤ seg dividend1 j nv := by positivity
      have hrem0 : (0 : Int) ≤ ((S - q * V D : Nat) : Int) := by positivity
      have hVDposI : (0 : Int) < V D := by exact_mod_cast hVDpos
      linarith [hkey, h1, hprod, hseg0, hrem0, hVDposI]
    have hrem_eq : S = q * V D + (S - q * V D) := by omega
    have hrem_lt : S - q * V D < V D := by
      have e : (q + 1) * V D = q * V D + V D := by ring
      omega
    have ht0 : top = k.val ∧ seg dividend1 j nv = S - q * V D := by
      rw [hqhat1_eq] at hkey
      have h1 : (S : Int) - q * V D = ((S - q * V D : Nat) : Int) := by
        simp only [Int.ofNat_sub hqV, Nat.cast_mul]
      have hseg_lt : seg dividend1 j nv < B ^ nv := seg_lt _ _ _
      have hrem_lt2 : S - q * V D < B ^ nv := by
        have hVD_lt : V D < B ^ nv := by
          rw [hVDseg]; exact seg_lt D 0 nv
        omega
      have hpos : (0 : Int) < B ^ nv := by positivity
      have htop_eq : top = k.val := by
        by_contra hc
        have hgt : (top : Int) ≥ k.val + 1 := by
          have hlt : k.val < top := by omega
          exact_mod_cast hlt
        have hprod : ((k.val : Int) + 1) * B ^ nv ≤ top * B ^ nv :=
          mul_le_mul_of_nonneg_right hgt (le_of_lt hpos)
        have hexp : ((k.val : Int) + 1) * B ^ nv
            = k.val * B ^ nv + B ^ nv := by ring
        push_cast at hkey
        have hsegI : (seg dividend1 j nv : Int) < B ^ nv := by
          exact_mod_cast hseg_lt
        have hremI : ((S - q * V D : Nat) : Int) < B ^ nv := by
          exact_mod_cast hrem_lt2
        linarith [hkey, h1, hprod, hexp, hsegI, hremI, hpos]
      refine ⟨htop_eq, ?_⟩
      have htop_eqI : (top : Int) = k.val := by exact_mod_cast htop_eq
      have h2 : (seg dividend1 j nv : Int) = ((S - q * V D : Nat) : Int) := by
        push_cast at hkey
        have hprod : (top : Int) * B ^ nv = k.val * B ^ nv := by
          rw [htop_eqI]
        linarith [hkey, h1, hprod]
      exact_mod_cast h2
    have ht_val0 : t.val = 0 := by
      rw [ht_val, ht0.1]
      have hkB : k.val < B := hmul.1
      have hBB : k.val ≤ B * B := by
        calc k.val ≤ B := by omega
        _ = B * 1 := by ring
        _ ≤ B * B := Nat.mul_le_mul_left B (by omega)
      rw [Nat.add_sub_cancel' hBB, Nat.mod_self]
    have hquot := spec_to_ok (update_word_spec Q index (by omega) i8)
      hquotient1
    have hi8_val : i8.val = q := by
      have := spec_to_ok (lo_spec qhat1) hi8
      rw [hqhat1_eq, Nat.mod_eq_of_lt hqB] at this
      exact this
    refine ⟨q, S - q * V D, hqB, hrem_lt, hrem_eq, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hquot.1, hi8_val]
    · intro i hi
      exact hquot.2.1 i hi
    · intro i hi
      exact hdiv2_out i hi
    · intro i hi1 hi2
      by_cases hh : j + nv = 4
      · omega
      · by_cases hie : i = j + nv
        · subst hie
          rw [hdiv2_head (by omega), ht_val0]
          simp
        · exact (hdiv2_out i (Or.inr (by omega))).trans (habove i (by omega) hi2)
    · by_cases hh : j + nv = 4
      · rw [hc1_val.1 hh, ht_val0]
        simp
      · rw [hc1_val.2 (by omega)]
        exact hcarry (by omega)
    · have hseg2 : seg dividend2 j nv = S - q * V D := by
        rw [hdiv2_seg, ht0.2]
      have hlow : seg dividend2 0 j = seg R 0 j := by
        apply seg_congr
        intro t ht
        exact hdiv2_out (0 + t) (Or.inl (by omega))
      have hc1 : c1.val = 0 := by
        by_cases hh : j + nv = 4
        · rw [hc1_val.1 hh, ht_val0]; simp
        · rw [hc1_val.2 (by omega)]; exact hcarry (by omega)
      have hdecomp := decomp_seg (R := dividend2) (c := c1.val)
        (j := j) (nv := nv) hj
        (fun i hi1 hi2 => by
          rw [hdiv2_out i (Or.inr hi1)]
          exact habove i hi1 hi2)
        (fun _ => hc1)
      have hhead2 : W dividend2 (j + nv) = 0 := by
        by_cases hh : j + nv = 4
        · rw [hh]
          simp [W, items_length]
        · rw [hdiv2_head (by omega), ht_val0]
          simp
      rw [hdecomp, hlow, hseg2]
      by_cases hh : j + nv = 4 <;> simp [hh, hc1, hhead2]
theorem outer_partial (D : U256) (nvUs : Std.Usize) (U0 : Nat)
    (hnv : 2 ≤ nvUs.val)
    (hDzero : ∀ i, nvUs.val ≤ i → i < 4 → W D i = 0)
    (hDtop : B ≤ 2 * W D (nvUs.val - 1))
    (hVDpos : 0 < V D) :
    ∀ (m : Nat) (iter : core.iter.adapters.rev.Rev
        (core.ops.range.Range Std.Usize)) (R Q : U256) (c : Std.U64),
      iter.iter.start.val = 0 → iter.iter.end.val = m →
      m + nvUs.val ≤ 5 →
      U0 = V Q * V D + (c.val * B ^ 4 + V R) →
      c.val * B ^ 4 + V R < V D * B ^ m →
      (∀ i, i < m → W Q i = 0) →
      (∀ i, m + nvUs.val - 1 < i → i < 4 → W R i = 0) →
      (m + nvUs.val - 1 < 4 → c.val = 0) →
      ∀ result : U256 × U256,
        math.u256_math.U256Muldiv.div_loop1 iter D R Q nvUs c
          = Result.ok result →
        U0 = V result.2 * V D + V result.1 ∧ V result.1 < V D := by
  intro m
  induction m with
  | zero =>
    intro iter R Q c hstart hend hmnv heq hlt hqlo habove hcarry result h
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    unfold Std.loop at h
    try dsimp only at h
    obtain ⟨r, hr, hrest34⟩ := bind_ok_inv h
    try dsimp only at hrest34
    unfold math.u256_math.U256Muldiv.div_loop1.body at hr
    try dsimp only at hr
    obtain ⟨⟨o, iter1⟩, ho, hrrest1⟩ := bind_ok_inv hr
    try dsimp only at hrest34
    have ho_post := spec_to_ok (rev_range_next_spec iter) ho
    rw [hstart, hend] at ho_post
    simp at ho_post
    obtain ⟨ho_none, -⟩ := ho_post
    subst ho_none
    have hr1 := ok_inj hrrest1
    subst hr1
    have hres := ok_inj hrest34
    subst hres
    have hnv4 : nvUs.val ≤ 4 := by
      by_contra hc
      push Not at hc
      have h1 : W D (nvUs.val - 1) = 0 := by
        unfold W
        simp [List.getElem!_eq_getElem?_getD, items_length,
          show ¬ nvUs.val - 1 < 4 by omega]
      have hB := B_pos
      omega
    have hc0 : c.val = 0 := hcarry (by omega)
    simp only [pow_zero, mul_one] at heq hlt
    constructor
    · simp [hc0] at heq
      omega
    · simp [hc0] at hlt
      omega
  | succ m ih =>
    intro iter R Q c hstart hend hmnv heq hlt hqlo habove hcarry result h
    unfold math.u256_math.U256Muldiv.div_loop1 at h
    unfold Std.loop at h
    try dsimp only at h
    obtain ⟨r, hr, hrest35⟩ := bind_ok_inv h
    try dsimp only at hrest35
    unfold math.u256_math.U256Muldiv.div_loop1.body at hr
    try dsimp only at hr
    obtain ⟨⟨o, iter1⟩, ho, hrrest2⟩ := bind_ok_inv hr
    try dsimp only at hrest35
    have ho_post := spec_to_ok (rev_range_next_spec iter) ho
    rw [hstart, hend] at ho_post
    simp at ho_post
    obtain ⟨jUs, ho_some, hjUs, hiter1_start, hiter1_end⟩ := ho_post
    subst ho_some
    obtain ⟨⟨⟨Q1, R1⟩, c1⟩, hdiv, hrrest3⟩ := bind_ok_inv hrrest2
    try dsimp only at hrest35
    have hr1 := ok_inj hrrest3
    subst hr1
    -- apply div_loop_partial at j = m
    have hj_eq : jUs.val = m := by omega
    have hSlt : seg R jUs.val nvUs.val +
        (if jUs.val + nvUs.val = 4 then c.val
         else W R (jUs.val + nvUs.val)) * B ^ nvUs.val < V D * B := by
      have hdecomp := decomp_seg (R := R) (c := c.val)
        (j := jUs.val) (nv := nvUs.val) (by omega)
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega))
      by_contra hc
      push Not at hc
      have hmul : B ^ jUs.val * (V D * B)
          ≤ B ^ jUs.val * (seg R jUs.val nvUs.val +
            (if jUs.val + nvUs.val = 4 then c.val
             else W R (jUs.val + nvUs.val)) * B ^ nvUs.val) :=
        Nat.mul_le_mul_left _ hc
      have hpow : B ^ (m + 1) = B ^ jUs.val * B := by
        rw [hj_eq, pow_succ]
      have e : V D * B ^ (m + 1) = B ^ jUs.val * (V D * B) := by
        rw [hpow]; ring
      omega
    obtain ⟨digit, rem, hdigit, hrem, hS_eq, hQ1_word, hQ1_out,
      hR1_out, hR1_head, hc1, hR1_eq⟩ :=
      div_loop_partial jUs nvUs R c D Q hnv (by omega) hDzero hDtop
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega)) hSlt _ hdiv
    dsimp only at hQ1_word hQ1_out hR1_out hR1_head hc1 hR1_eq hS_eq
    apply ih iter1 R1 Q1 c1
    · rw [hiter1_start]; exact hstart
    · omega
    · omega
    · -- equation
      have hVQ1 : V Q1 = V Q + digit * B ^ jUs.val := by
        have h1 : V Q1 + W Q jUs.val * B ^ jUs.val
            = V Q + digit * B ^ jUs.val := by
          rw [V_eq, V_eq]
          have hj4 : jUs.val = 0 ∨ jUs.val = 1 ∨ jUs.val = 2
              ∨ jUs.val = 3 := by omega
          rcases hj4 with hh|hh|hh|hh <;> rw [hh] at hQ1_word <;>
            simp [hh, hQ1_word, hQ1_out] <;> ring
        have hWQ : W Q jUs.val = 0 := hqlo jUs.val (by omega)
        rw [hWQ] at h1
        simpa using h1
      have hdecomp := decomp_seg (R := R) (c := c.val)
        (j := jUs.val) (nv := nvUs.val) (by omega)
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega))
      rw [heq, hVQ1]
      have hS_eq2 : seg R jUs.val nvUs.val +
          (if jUs.val + nvUs.val = 4 then c.val
           else W R (jUs.val + nvUs.val)) * B ^ nvUs.val
          = digit * V D + rem := hS_eq
      have hlow : seg R1 0 jUs.val = seg R 0 jUs.val := by
        apply seg_congr
        intro t ht
        exact hR1_out (0 + t) (Or.inl (by omega))
      have e1 : (V Q + digit * B ^ jUs.val) * V D
          = V Q * V D + digit * B ^ jUs.val * V D := by ring
      have e2 : B ^ jUs.val * (digit * V D + rem)
          = digit * B ^ jUs.val * V D + B ^ jUs.val * rem := by ring
      have hdecomp2 : c.val * B ^ 4 + V R
          = seg R 0 jUs.val + B ^ jUs.val * (seg R jUs.val nvUs.val +
            (if jUs.val + nvUs.val = 4 then c.val
             else W R (jUs.val + nvUs.val)) * B ^ nvUs.val) := hdecomp
      have hmulS : B ^ jUs.val * (seg R jUs.val nvUs.val +
            (if jUs.val + nvUs.val = 4 then c.val
             else W R (jUs.val + nvUs.val)) * B ^ nvUs.val)
          = B ^ jUs.val * (digit * V D + rem) := by
        rw [hS_eq2]
      omega
    · -- bound
      have hlow_lt : seg R 0 jUs.val < B ^ jUs.val := seg_lt R 0 jUs.val
      have hmul : B ^ jUs.val * rem ≤ B ^ jUs.val * (V D - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpow : B ^ m = B ^ jUs.val := by rw [hj_eq]
      rw [hR1_eq]
      have h1 : seg R 0 jUs.val + B ^ jUs.val * rem
          < B ^ jUs.val * V D := by
        have hpos : 0 < B ^ jUs.val := Nat.pow_pos B_pos
        have hmul2 : B ^ jUs.val * (V D - 1) + B ^ jUs.val
            = B ^ jUs.val * V D := by
          rw [Nat.mul_sub, mul_one, Nat.sub_add_cancel]
          have hle : B ^ jUs.val ≤ V D * B ^ jUs.val :=
            Nat.le_mul_of_pos_left _ hVDpos
          have hcomm : V D * B ^ jUs.val = B ^ jUs.val * V D := by ring
          omega
        omega
      have e : V D * B ^ m = B ^ jUs.val * V D := by rw [hpow]; ring
      omega
    · intro i hi
      rw [hQ1_out i (by omega)]
      exact hqlo i (by omega)
    · intro i hi1 hi2
      by_cases hie : i = jUs.val + nvUs.val
      · subst hie
        exact hR1_head (jUs.val + nvUs.val) (le_refl _) hi2
      · rw [hR1_out i (Or.inr (by omega))]
        exact habove i (by omega) hi2
    · intro _
      exact hc1
    · exact hrest35
theorem div_main (n d q r : U256) (return_remainder : Bool)
    (h : math.u256_math.U256Muldiv.div n d return_remainder
      = Result.ok (q, r)) :
    V q = V n / V d ∧ V r = (if return_remainder then V n % V d else 0) := by
  unfold math.u256_math.U256Muldiv.div at h
  obtain ⟨dividend, hdividend, hrest36⟩ := bind_ok_inv h
  try dsimp only at hrest36
  have hdividend_eq : dividend = n := by
    have h2 := spec_to_ok (copy_spec n) hdividend
    exact h2
  rw [hdividend_eq] at hrest36
  obtain ⟨quotient, hquotient, hrest37⟩ := bind_ok_inv hrest36
  try dsimp only at hrest37
  have hquotient_post := spec_to_ok (new_spec 0#u128 0#u128) hquotient
  have hVquotient : V quotient = 0 := by
    rw [hquotient_post.2.2.2.2]; simp
  have hWquotient : ∀ i, i < 4 → W quotient i = 0 := by
    intro i hi
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with hh|hh|hh|hh <;> subst hh <;>
      simp [hquotient_post]
  obtain ⟨ndUs, hndUs, hrest38⟩ := bind_ok_inv hrest37
  try dsimp only at hrest38
  obtain ⟨nvUs, hnvUs, hrest39⟩ := bind_ok_inv hrest38
  try dsimp only at hrest39
  have hnd_post : num_words_post n ndUs :=
    spec_to_ok (num_words_spec n) hndUs
  have hnv_post : num_words_post d nvUs :=
    spec_to_ok (num_words_spec d) hnvUs
  obtain ⟨hnd_le, hVn_lt, hnd_or, hnd_zero, hnd_top⟩ := hnd_post
  obtain ⟨hnv_le, hVd_lt, hnv_or, hnv_zero, hnv_top⟩ := hnv_post
  obtain ⟨u, hu, hrest40⟩ := bind_ok_inv hrest39
  try dsimp only at hrest40
  have hnv_ne : nvUs.val ≠ 0 := by
    intro hc
    have hcond : nvUs = 0#usize := by
      apply Std.UScalar.eq_of_val_eq
      simp [hc]
    simp only [Std.massert, hcond] at hu
    simp at hu
  have hVd_pos : 0 < V d := by
    rcases hnv_or with hh|hh
    · omega
    · have hpow : 0 < B ^ (nvUs.val - 1) := Nat.pow_pos B_pos
      omega
  -- helper: conclude from equation + bound
  have conclude : ∀ (qq rr : Nat), V n = qq * V d + rr → rr < V d →
      V q = qq ∧ V r = (if return_remainder then rr else 0) →
      V q = V n / V d ∧ V r = (if return_remainder then V n % V d else 0) := by
    intro qq rr heq hrr hqr
    have hdm := div_mod_eq_of_eq hVd_pos heq hrr
    constructor
    · rw [hqr.1, hdm.1]
    · rw [hqr.2]
      by_cases hrr2 : return_remainder <;> simp [hrr2, hdm.2]
  by_cases hnd0 : ndUs.val = 0
  · have hcond : ndUs = 0#usize := by
      apply Std.UScalar.eq_of_val_eq
      simp [hnd0]
    rw [if_pos hcond] at hrest40
    have hres := ok_inj hrest40
    injection hres with hq hr
    subst hq; subst hr
    have hVn0 : V n = 0 := by
      rw [hnd0] at hVn_lt
      simp at hVn_lt
      omega
    apply conclude 0 0
    · simp [hVn0]
    · exact hVd_pos
    · constructor <;> simp [hVquotient]
  have hcond_nd : ndUs ≠ 0#usize := by
    intro hc
    apply hnd0
    have := congrArg Std.UScalar.val hc
    simpa using this
  rw [if_neg hcond_nd] at hrest40
  by_cases hlt : ndUs.val < nvUs.val
  · have hcond : ndUs < nvUs := by
      show ndUs.val < nvUs.val
      exact hlt
    rw [if_pos hcond] at hrest40
    have hVn_lt_Vd : V n < V d := by
      rcases hnv_or with hh|hh
      · omega
      · have hpow : B ^ ndUs.val ≤ B ^ (nvUs.val - 1) := by
          apply Nat.pow_le_pow_right (by simp [B])
          omega
        omega
    by_cases hrr : return_remainder
    · rw [if_pos hrr] at hrest40
      have hres := ok_inj hrest40
      injection hres with hq hr
      subst hq; subst hr
      apply conclude 0 (V n)
      · simp
      · exact hVn_lt_Vd
      · constructor <;> simp [hVquotient, hrr]
    · rw [if_neg hrr] at hrest40
      have hres := ok_inj hrest40
      injection hres with hq hr
      subst hq; subst hr
      apply conclude 0 (V n)
      · simp
      · exact hVn_lt_Vd
      · constructor <;> simp [hVquotient, hrr]
  have hcond_lt : ¬ ndUs < nvUs := by
    show ¬ ndUs.val < nvUs.val
    omega
  rw [if_neg hcond_lt] at hrest40
  by_cases hnd3 : ndUs.val < 3
  · have hcond : ndUs < 3#usize := by
      show ndUs.val < (3#usize).val
      simp
      exact hnd3
    rw [if_pos hcond] at hrest40
    obtain ⟨r1, hr1, hrest41⟩ := bind_ok_inv hrest40
    try dsimp only at hrest41
    obtain ⟨dividend1, hdividend1, hrest42⟩ := bind_ok_inv hrest41
    try dsimp only at hrest42
    have hdividend1_val : dividend1.val = V n := by
      have hpost := spec_to_ok (try_into_u128_spec n) hr1
      cases r1 with
      | Ok u =>
        have h1 := ok_inj hdividend1
        subst h1
        exact hpost
      | Err e =>
        unfold core.result.Result.unwrap at hdividend1
        simp at hdividend1
    obtain ⟨r2, hr2, hrest43⟩ := bind_ok_inv hrest42
    try dsimp only at hrest43
    obtain ⟨divisor1, hdivisor1, hrest44⟩ := bind_ok_inv hrest43
    try dsimp only at hrest44
    have hdivisor1_val : divisor1.val = V d := by
      have hpost := spec_to_ok (try_into_u128_spec d) hr2
      cases r2 with
      | Ok u =>
        have h1 := ok_inj hdivisor1
        subst h1
        exact hpost
      | Err e =>
        unfold core.result.Result.unwrap at hdivisor1
        simp at hdivisor1
    obtain ⟨quotient1, hquotient1, hrest45⟩ := bind_ok_inv hrest44
    try dsimp only at hrest45
    have hquotient1_val : quotient1.val = V n / V d := by
      have := div_ok_val (by rw [hdivisor1_val]; omega) hquotient1
      rwa [hdividend1_val, hdivisor1_val] at this
    by_cases hrr : return_remainder
    · rw [if_pos hrr] at hrest45
      obtain ⟨remainder, hremainder, hrest46⟩ := bind_ok_inv hrest45
      try dsimp only at hrest46
      have hremainder_val : remainder.val = V n % V d := by
        have := rem_ok_val (by rw [hdivisor1_val]; omega) hremainder
        rwa [hdividend1_val, hdivisor1_val] at this
      obtain ⟨um, hum, hrest47⟩ := bind_ok_inv hrest46
      try dsimp only at hrest47
      obtain ⟨um1, hum1, hrest48⟩ := bind_ok_inv hrest47
      try dsimp only at hrest48
      have hres := ok_inj hrest48
      injection hres with hq hr
      subst hq; subst hr
      have hum_post := spec_to_ok (new_spec 0#u128 quotient1) hum
      have hum1_post := spec_to_ok (new_spec 0#u128 remainder) hum1
      constructor
      · rw [hum_post.2.2.2.2, hquotient1_val]; simp
      · rw [hum1_post.2.2.2.2, hremainder_val]; simp [hrr]
    · rw [if_neg hrr] at hrest45
      obtain ⟨um, hum, hrest49⟩ := bind_ok_inv hrest45
      try dsimp only at hrest49
      have hres := ok_inj hrest49
      injection hres with hq hr
      subst hq; subst hr
      have hum_post := spec_to_ok (new_spec 0#u128 quotient1) hum
      constructor
      · rw [hum_post.2.2.2.2, hquotient1_val]; simp
      · simp [hVquotient, hrr]
  have hcond_nd3 : ¬ ndUs < 3#usize := by
    show ¬ ndUs.val < (3#usize).val
    simp
    omega
  rw [if_neg hcond_nd3] at hrest40
  by_cases hnv1 : nvUs.val = 1
  · have hcond : nvUs = 1#usize := by
      apply Std.UScalar.eq_of_val_eq
      simp [hnv1]
    rw [if_pos hcond] at hrest40
    obtain ⟨iter, hiter, hrest50⟩ := bind_ok_inv hrest40
    try dsimp only at hrest50
    have hiter_eq : iter.iter.start.val = 0 ∧ iter.iter.end.val = ndUs.val := by
      have h1 := ok_inj hiter
      subst h1
      simp
    obtain ⟨⟨quotient1, k⟩, hsingle, hrest51⟩ := bind_ok_inv hrest50
    try dsimp only at hrest51
    have hWd0 : W d 0 = V d := by
      have h1 : V d = seg d 0 1 :=
        V_eq_seg_of_zero_above' (by omega) (fun i hi1 hi2 => hnv_zero i (by omega) hi2)
      rw [h1]
      simp [seg]
    have hsingle_post : seg n 0 ndUs.val
        = seg quotient1 0 ndUs.val * W d 0 + k.val
        ∧ k.val < W d 0
        ∧ ∀ i, ndUs.val ≤ i → i < 4 → W quotient1 i = 0 := by
      have hspec := single_div_spec d n ndUs.val hnd_le
        (by rw [hWd0]; exact hVd_pos) iter quotient 0#u128 hiter_eq.1
        (by omega) (by simp [hWd0, hVd_pos])
        (by simp [seg, hiter_eq.2])
        (fun i hi => hWquotient i (by omega))
        (fun i hi1 hi2 => hWquotient i hi2)
      have := spec_to_ok hspec hsingle
      exact this
    have hVn_seg : V n = seg n 0 ndUs.val :=
      V_eq_seg_of_zero_above' hnd_le hnd_zero
    have hVq1_seg : V quotient1 = seg quotient1 0 ndUs.val :=
      V_eq_seg_of_zero_above' hnd_le hsingle_post.2.2
    by_cases hrr : return_remainder
    · simp only [hrr, ↓reduceIte] at hrest51
      obtain ⟨um, hum, hrest52⟩ := bind_ok_inv hrest51
      try dsimp only at hrest52
      have hres := ok_inj hrest52
      injection hres with hq hr
      subst hq; subst hr
      have hum_post := spec_to_ok (new_spec 0#u128 k) hum
      apply conclude (V quotient1) k.val
      · rw [hVn_seg, hsingle_post.1, ← hVq1_seg, hWd0]
      · rw [← hWd0]; exact hsingle_post.2.1
      · constructor
        · rfl
        · rw [hum_post.2.2.2.2]; simp [hrr]
    · simp only [hrr, ↓reduceIte] at hrest51
      have hres := ok_inj hrest51
      injection hres with hq hr
      subst hq; subst hr
      apply conclude (V quotient1) k.val
      · rw [hVn_seg, hsingle_post.1, ← hVq1_seg, hWd0]
      · rw [← hWd0]; exact hsingle_post.2.1
      · constructor
        · rfl
        · simp [hVquotient, hrr]
  have hcond_nv1 : nvUs ≠ 1#usize := by
    intro hc
    apply hnv1
    have := congrArg Std.UScalar.val hc
    simpa using this
  rw [if_neg hcond_nv1] at hrest40
  -- Knuth case
  have hnv2 : 2 ≤ nvUs.val := by omega
  have hnd_ge : nvUs.val ≤ ndUs.val := by omega
  obtain ⟨i, hi, hrest53⟩ := bind_ok_inv hrest40
  try dsimp only at hrest53
  have hi_val : i.val = nvUs.val - 1 := by
    have := (sub_ok_val hi).1
    simp at this
    omega
  obtain ⟨i1, hi1, hrest54⟩ := bind_ok_inv hrest53
  try dsimp only at hrest54
  have hi1_val : i1.val = W d (nvUs.val - 1) := by
    have := spec_to_ok (get_word_spec d i (by omega)) hi1
    rwa [hi_val] at this
  obtain ⟨s, hs, hrest55⟩ := bind_ok_inv hrest54
  try dsimp only at hrest55
  have hs_eq : s = core.num.U64.leading_zeros i1 := by
    simp only [Std.lift] at hs
    have h1 := ok_inj hs
    exact h1.symm
  have hs_post := leading_zeros_spec i1 (by
    rw [hi1_val]
    exact hnv_top (by omega))
  rw [← hs_eq] at hs_post
  obtain ⟨hs_lt, hs_lo, hs_hi⟩ := hs_post
  rw [hi1_val] at hs_lo hs_hi
  obtain ⟨i2, hi2, hrest56⟩ := bind_ok_inv hrest55
  try dsimp only at hrest56
  have hi2_val : i2.val = ndUs.val - 1 := by
    have := (sub_ok_val hi2).1
    simp at this
    omega
  obtain ⟨i3, hi3, hrest57⟩ := bind_ok_inv hrest56
  try dsimp only at hrest57
  have hi3_val : i3.val = W n (ndUs.val - 1) := by
    have := spec_to_ok (get_word_spec n i2 (by omega)) hi3
    rwa [hi2_val] at this
  obtain ⟨b, hb, hrest58⟩ := bind_ok_inv hrest57
  try dsimp only at hrest58
  have hb_eq : b = core.num.U64.leading_zeros i3 := by
    simp only [Std.lift] at hb
    have h1 := ok_inj hb
    exact h1.symm
  have hb_post := leading_zeros_spec i3 (by
    rw [hi3_val]
    exact hnd_top (by omega))
  rw [← hb_eq] at hb_post
  obtain ⟨hb_lt, hb_lo, hb_hi⟩ := hb_post
  rw [hi3_val] at hb_lo hb_hi
  obtain ⟨⟨dividend1, carry⟩, hcarry_branch, hrest59⟩ := bind_ok_inv hrest58
  try dsimp only at hrest59
  have hdividend1_eq : dividend1 = n := by
    by_cases hnd4 : ndUs.val = 4
    · have hcond : ndUs = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hnd4, num_words_const_val]
      rw [if_pos hcond] at hcarry_branch
      by_cases hbs : b.val < s.val
      · have hcond2 : b < s := by
          show b.val < s.val
          exact hbs
        rw [if_pos hcond2] at hcarry_branch
        obtain ⟨i4, hi4, hcarry_branchrest1⟩ := bind_ok_inv hcarry_branch
        try dsimp only at hrest59
        obtain ⟨i5, hi5, hcarry_branchrest2⟩ := bind_ok_inv hcarry_branchrest1
        try dsimp only at hrest59
        obtain ⟨carry1, hcarry1, hcarry_branchrest3⟩ := bind_ok_inv hcarry_branchrest2
        try dsimp only at hrest59
        have h1 := ok_inj hcarry_branchrest3
        injection h1 with h2 h3
        exact h2.symm
      · have hcond2 : ¬ b < s := by
          show ¬ b.val < s.val
          omega
        rw [if_neg hcond2] at hcarry_branch
        have h1 := ok_inj hcarry_branch
        injection h1 with h2 h3
        exact h2.symm
    · have hcond : ndUs ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hnd4
        have := congrArg Std.UScalar.val hc
        simp [num_words_const_val] at this
        omega
      rw [if_neg hcond] at hcarry_branch
      have h1 := ok_inj hcarry_branch
      injection h1 with h2 h3
      exact h2.symm
  rw [hdividend1_eq] at hrest59
  have hcarry_val : carry.val =
      if ndUs.val = 4 ∧ b.val < s.val
      then W n (ndUs.val - 1) / 2 ^ (64 - s.val) else 0 := by
    by_cases hnd4 : ndUs.val = 4
    · have hcond : ndUs = math.u256_math.NUM_WORDS := by
        apply Std.UScalar.eq_of_val_eq
        simp [hnd4, num_words_const_val]
      rw [if_pos hcond] at hcarry_branch
      by_cases hbs : b.val < s.val
      · have hcond2 : b < s := by
          show b.val < s.val
          exact hbs
        rw [if_pos hcond2] at hcarry_branch
        obtain ⟨i4, hi4, hcarry_branchrest4⟩ := bind_ok_inv hcarry_branch
        try dsimp only at hrest59
        obtain ⟨i5, hi5, hcarry_branchrest5⟩ := bind_ok_inv hcarry_branchrest4
        try dsimp only at hrest59
        obtain ⟨carry1, hcarry1, hcarry_branchrest6⟩ := bind_ok_inv hcarry_branchrest5
        try dsimp only at hrest59
        have h1 := ok_inj hcarry_branchrest6
        injection h1 with h2 h3
        subst h3
        have hi4_val : i4.val = W n (ndUs.val - 1) := by
          have hspec : Std.Array.index_usize n.items i2
              ⦃ r => r.val = W n i2.val ⦄ := by
            have _st_copy_spec := @copy_spec
            have _st_get_word_spec := @get_word_spec
            have _st_get_word_u128_spec := @get_word_u128_spec
            have _st_update_word_spec := @update_word_spec
            have _st_rev_range_next_spec := @rev_range_next_spec
            have _st_lo_u128_spec := @lo_u128_spec
            have _st_hi_u128_spec := @hi_u128_spec
            have _st_lo_spec := @lo_spec
            have _st_hi_spec := @hi_spec
            have _st_hi_lo_spec := @hi_lo_spec
            have _st_new_spec := @new_spec
            have _st_num_words_spec := @num_words_spec
            have _st_try_into_u128_spec := @try_into_u128_spec
            have _st_mulsub_spec := @mulsub_spec
            have _st_addback_spec := @addback_spec
            have _st_shift_right_loop0_spec := @shift_right_loop0_spec
            have _st_shift_left_loop1_spec := @shift_left_loop1_spec
            have _st_shift_right_loop1_spec := @shift_right_loop1_spec
            have _st_single_div_spec := @single_div_spec
            step*
            have e1 : r.val = W n i2.val := by
              rw [r_post]
              exact (W_list n i2.val (by omega)).symm
            rw [e1, hi2_val]
          have := spec_to_ok hspec hi4
          rwa [hi2_val] at this
        have hi5_val : i5.val = 64 - s.val := by
          have := (sub_ok_val hi5).1
          simp [resolution_val] at this
          omega
        have := shr_ok_val (by omega) hcarry1
        rw [hi4_val, hi5_val] at this
        simp [hnd4, hbs, this]
      · have hcond2 : ¬ b < s := by
          show ¬ b.val < s.val
          omega
        rw [if_neg hcond2] at hcarry_branch
        have h1 := ok_inj hcarry_branch
        injection h1 with h2 h3
        subst h3
        simp [hnd4, hbs]
    · have hcond : ndUs ≠ math.u256_math.NUM_WORDS := by
        intro hc
        apply hnd4
        have := congrArg Std.UScalar.val hc
        simp [num_words_const_val] at this
        omega
      rw [if_neg hcond] at hcarry_branch
      have h1 := ok_inj hcarry_branch
      injection h1 with h2 h3
      subst h3
      simp [hnd4]
  obtain ⟨dividend2, hdividend2, hrest60⟩ := bind_ok_inv hrest59
  try dsimp only at hrest60
  obtain ⟨divisor1, hdivisor1, hrest61⟩ := bind_ok_inv hrest60
  try dsimp only at hrest61
  have hdiv2_post := spec_to_ok (shift_left_spec n s hs_lt) hdividend2
  have hdivisor1_post := spec_to_ok (shift_left_spec d s hs_lt) hdivisor1
  -- normalized divisor value
  have hVd_shift_lt : V d * 2 ^ s.val < B ^ 4 := by
    have htop_bound : V d < B ^ (nvUs.val - 1) * 2 ^ (64 - s.val) := by
      have hsplit : V d = seg d 0 (nvUs.val - 1)
          + B ^ (nvUs.val - 1) * W d (nvUs.val - 1) := by
        have h1 : V d = seg d 0 nvUs.val :=
          V_eq_seg_of_zero_above' hnv_le hnv_zero
        rw [h1]
        have e : nvUs.val = (nvUs.val - 1) + 1 := by omega
        conv_lhs => rw [e]
        rw [seg_succ]
        simp
        ring
      have hlow : seg d 0 (nvUs.val - 1) < B ^ (nvUs.val - 1) :=
        seg_lt d 0 _
      have hmul : B ^ (nvUs.val - 1) * W d (nvUs.val - 1)
          ≤ B ^ (nvUs.val - 1) * (2 ^ (64 - s.val) - 1) :=
        Nat.mul_le_mul_left _ (by omega)
      have hpos : 0 < B ^ (nvUs.val - 1) := Nat.pow_pos B_pos
      nlinarith [hsplit, hlow, hmul, hpos, hs_hi]
    have hpow : 2 ^ (64 - s.val) * 2 ^ s.val = B := by
      rw [← pow_add]
      have e : 64 - s.val + s.val = 64 := by omega
      rw [e]
      rfl
    have h1 : V d * 2 ^ s.val
        < B ^ (nvUs.val - 1) * 2 ^ (64 - s.val) * 2 ^ s.val :=
      Nat.mul_lt_mul_of_lt_of_le htop_bound (le_refl _) (by positivity)
    have h2 : B ^ (nvUs.val - 1) * 2 ^ (64 - s.val) * 2 ^ s.val
        = B ^ nvUs.val := by
      have e1 : B ^ (nvUs.val - 1) * B = B ^ nvUs.val := by
        rw [← pow_succ]
        congr 1
        omega
      calc B ^ (nvUs.val - 1) * 2 ^ (64 - s.val) * 2 ^ s.val
          = B ^ (nvUs.val - 1) * (2 ^ (64 - s.val) * 2 ^ s.val) := by ring
      _ = B ^ (nvUs.val - 1) * B := by rw [hpow]
      _ = B ^ nvUs.val := e1
    have h3 : B ^ nvUs.val ≤ B ^ 4 := by
      apply Nat.pow_le_pow_right (by simp [B]) hnv_le
    omega
  have hVdivisor1 : V divisor1 = V d * 2 ^ s.val := by
    rw [hdivisor1_post.1, Nat.mod_eq_of_lt hVd_shift_lt]
  have hdivisor1_zero : ∀ i, nvUs.val ≤ i → i < 4 → W divisor1 i = 0 := by
    intro i hi1 hi2
    rw [hdivisor1_post.2.2 i hi2]
    by_cases hs0 : s.val = 0
    · simp [hs0, hnv_zero i hi1 hi2, Nat.mod_eq_of_lt (W_lt d i)]
    · have hWi : W d i = 0 := hnv_zero i hi1 hi2
      by_cases hie : i = nvUs.val
      · subst hie
        have hdiv0 : W d (nvUs.val - 1) / 2 ^ (64 - s.val) = 0 :=
          Nat.div_eq_of_lt hs_hi
        simp [hWi, hs0, hdiv0, show nvUs.val ≠ 0 by omega]
      · have hWi1 : W d (i - 1) = 0 := hnv_zero (i - 1) (by omega) (by omega)
        simp [hWi, hs0, hWi1, show i ≠ 0 by omega]
  have hdivisor1_top : B ≤ 2 * W divisor1 (nvUs.val - 1) := by
    rw [hdivisor1_post.2.2 (nvUs.val - 1) (by omega)]
    by_cases hs0 : s.val = 0
    · simp [hs0, Nat.mod_eq_of_lt (W_lt d _)]
      have h1 : 2 ^ 63 ≤ W d (nvUs.val - 1) := by
        have := hs_lo
        simp [hs0] at this
        exact this
      have hB2 : B = 2 * 2 ^ 63 := by simp [B]
      omega
    · have hmod : (W d (nvUs.val - 1) * 2 ^ s.val) % B
          = W d (nvUs.val - 1) * 2 ^ s.val := by
        apply Nat.mod_eq_of_lt
        have h1 : W d (nvUs.val - 1) * 2 ^ s.val
            < 2 ^ (64 - s.val) * 2 ^ s.val :=
          Nat.mul_lt_mul_of_lt_of_le hs_hi (le_refl _) (by positivity)
        have hpow : 2 ^ (64 - s.val) * 2 ^ s.val = B := by
          rw [← pow_add]
          have e : 64 - s.val + s.val = 64 := by omega
          rw [e]
          rfl
        omega
      simp [hs0, hmod, show nvUs.val - 1 ≠ 0 by omega]
      have h1 : 2 ^ 63 ≤ W d (nvUs.val - 1) * 2 ^ s.val := by
        have h2 : 2 ^ (63 - s.val) * 2 ^ s.val
            ≤ W d (nvUs.val - 1) * 2 ^ s.val :=
          Nat.mul_le_mul_right _ hs_lo
        have hpow : 2 ^ (63 - s.val) * 2 ^ s.val = 2 ^ 63 := by
          rw [← pow_add]
          congr 1
          omega
        omega
      have hB2 : B = 2 * 2 ^ 63 := by simp [B]
      calc B = 2 * 2 ^ 63 := hB2
      _ ≤ 2 * (W d (nvUs.val - 1) * 2 ^ s.val) :=
          Nat.mul_le_mul_left 2 h1
      _ ≤ 2 * (W d (nvUs.val - 1) * 2 ^ s.val
            + W d (nvUs.val - 1 - 1) / 2 ^ (64 - s.val)) :=
          Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
  -- shifted dividend total
  have hU0 : carry.val * B ^ 4 + V dividend2 = V n * 2 ^ s.val := by
    rw [hdiv2_post.1]
    by_cases hcase : ndUs.val = 4 ∧ b.val < s.val
    · obtain ⟨hnd4, hbs⟩ := hcase
      rw [hcarry_val]
      simp [hnd4, hbs]
      have hsplit : V n = seg n 0 3 + B ^ 3 * W n 3 := by
        rw [V_eq_seg]
        have e : (4 : Nat) = 3 + 1 := rfl
        conv_lhs => rw [e]
        rw [seg_succ]
        simp
        ring
      have hlow : seg n 0 3 < B ^ 3 := seg_lt n 0 3
      have htop3 : W n (ndUs.val - 1) = W n 3 := by
        congr 2
        omega
      have hdivmod := div_mod_eq_of_eq (a := V n * 2 ^ s.val)
        (b := B ^ 4) (q := W n 3 / 2 ^ (64 - s.val))
        (r := (V n * 2 ^ s.val) % B ^ 4) (Nat.pow_pos B_pos)
        (by
          have hpow1 : 2 ^ (64 - s.val) * 2 ^ s.val = B := by
            rw [← pow_add]
            have e : 64 - s.val + s.val = 64 := by omega
            rw [e]
            rfl
          have hcle : W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val) ≤ W n 3 :=
            Nat.div_mul_le_self _ _
          have hclt : W n 3 < (W n 3 / 2 ^ (64 - s.val) + 1)
              * 2 ^ (64 - s.val) := by
            have h1 := Nat.div_add_mod (W n 3) (2 ^ (64 - s.val))
            have h2 : W n 3 % 2 ^ (64 - s.val) < 2 ^ (64 - s.val) :=
              Nat.mod_lt _ (by positivity)
            have e : (W n 3 / 2 ^ (64 - s.val) + 1) * 2 ^ (64 - s.val)
                = W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val)
                  + 2 ^ (64 - s.val) := by ring
            rw [e]
            have hcomm : W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val)
                = 2 ^ (64 - s.val) * (W n 3 / 2 ^ (64 - s.val)) := by ring
            omega
          have hB4 : B ^ 4 = B ^ 3 * B := by ring
          have hmod_lt : (V n * 2 ^ s.val) % B ^ 4 < B ^ 4 :=
            Nat.mod_lt _ (Nat.pow_pos B_pos)
          have hdm := Nat.div_add_mod (V n * 2 ^ s.val) (B ^ 4)
          -- show quotient equals carry via bounds
          have hq_eq : V n * 2 ^ s.val / B ^ 4
              = W n 3 / 2 ^ (64 - s.val) := by
            apply Nat.div_eq_of_lt_le
            · -- q*B^4 ≤ Vn*2^s
              have h1 : W n 3 / 2 ^ (64 - s.val) * B ^ 4
                  = (W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val))
                    * B ^ 3 * 2 ^ s.val := by
                rw [hB4]
                have h2 : W n 3 / 2 ^ (64 - s.val) * B
                    = W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val)
                      * 2 ^ s.val := by
                  calc W n 3 / 2 ^ (64 - s.val) * B
                      = W n 3 / 2 ^ (64 - s.val)
                        * (2 ^ (64 - s.val) * 2 ^ s.val) := by rw [hpow1]
                  _ = W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val)
                        * 2 ^ s.val := by ring
                calc W n 3 / 2 ^ (64 - s.val) * (B ^ 3 * B)
                    = B ^ 3 * (W n 3 / 2 ^ (64 - s.val) * B) := by ring
                _ = B ^ 3 * (W n 3 / 2 ^ (64 - s.val)
                      * 2 ^ (64 - s.val) * 2 ^ s.val) := by rw [h2]
                _ = (W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val))
                      * B ^ 3 * 2 ^ s.val := by ring
              rw [h1, hsplit]
              have h2 : (W n 3 / 2 ^ (64 - s.val) * 2 ^ (64 - s.val))
                  * B ^ 3 * 2 ^ s.val
                  ≤ W n 3 * B ^ 3 * 2 ^ s.val := by
                apply Nat.mul_le_mul_right
                apply Nat.mul_le_mul_right
                exact hcle
              nlinarith [h2]
            · -- (q+1)*B^4 > Vn*2^s
              have h1 : V n < B ^ 3 * (W n 3 + 1) := by
                rw [hsplit]
                nlinarith [hlow]
              have h2 : W n 3 + 1 ≤ (W n 3 / 2 ^ (64 - s.val) + 1)
                  * 2 ^ (64 - s.val) := by omega
              have h3 : V n * 2 ^ s.val
                  < B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1)
                    * 2 ^ (64 - s.val)) * 2 ^ s.val := by
                apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _)
                  (by positivity)
                calc V n < B ^ 3 * (W n 3 + 1) := h1
                _ ≤ B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1)
                    * 2 ^ (64 - s.val)) :=
                  Nat.mul_le_mul_left _ h2
              have h4 : B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1)
                    * 2 ^ (64 - s.val)) * 2 ^ s.val
                  = (W n 3 / 2 ^ (64 - s.val) + 1) * B ^ 4 := by
                rw [hB4]
                have : (W n 3 / 2 ^ (64 - s.val) + 1)
                    * 2 ^ (64 - s.val) * 2 ^ s.val
                    = (W n 3 / 2 ^ (64 - s.val) + 1) * B := by
                  calc (W n 3 / 2 ^ (64 - s.val) + 1)
                        * 2 ^ (64 - s.val) * 2 ^ s.val
                      = (W n 3 / 2 ^ (64 - s.val) + 1)
                        * (2 ^ (64 - s.val) * 2 ^ s.val) := by ring
                  _ = (W n 3 / 2 ^ (64 - s.val) + 1) * B := by rw [hpow1]
                calc B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1)
                        * 2 ^ (64 - s.val)) * 2 ^ s.val
                    = B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1)
                        * 2 ^ (64 - s.val) * 2 ^ s.val) := by ring
                _ = B ^ 3 * ((W n 3 / 2 ^ (64 - s.val) + 1) * B) := by
                      rw [this]
                _ = (W n 3 / 2 ^ (64 - s.val) + 1) * (B ^ 3 * B) := by ring
              rw [h4] at h3
              exact h3
          have hcomm : W n 3 / 2 ^ (64 - s.val) * B ^ 4
              = B ^ 4 * (V n * 2 ^ s.val / B ^ 4) := by
            rw [hq_eq]; ring
          omega)
        (Nat.mod_lt _ (Nat.pow_pos B_pos))
      have hdm2 := Nat.div_add_mod (V n * 2 ^ s.val) (B ^ 4)
      rw [hdivmod.1] at hdm2
      have hcomm : B ^ 4 * (W n 3 / 2 ^ (64 - s.val))
          = W n 3 / 2 ^ (64 - s.val) * B ^ 4 := by ring
      omega
    · have hcarry0 : carry.val = 0 := by
        rw [hcarry_val]
        simp [hcase]
      rw [hcarry0]
      simp only [zero_mul, zero_add]
      rw [Nat.mod_eq_of_lt]
      by_cases hnd4 : ndUs.val = 4
      · have hbs : s.val ≤ b.val := by
          by_contra hc
          push Not at hc
          exact hcase ⟨hnd4, hc⟩
        have htop_bound : V n < B ^ 3 * 2 ^ (64 - b.val) := by
          have hsplit : V n = seg n 0 3 + B ^ 3 * W n 3 := by
            rw [V_eq_seg]
            have e : (4 : Nat) = 3 + 1 := rfl
            conv_lhs => rw [e]
            rw [seg_succ]
            simp
            ring
          have hlow : seg n 0 3 < B ^ 3 := seg_lt n 0 3
          have htop3 : W n (ndUs.val - 1) = W n 3 := by
            congr 2
            omega
          rw [htop3] at hb_hi
          have hmul : B ^ 3 * W n 3 ≤ B ^ 3 * (2 ^ (64 - b.val) - 1) :=
            Nat.mul_le_mul_left _ (by omega)
          have hpos : 0 < B ^ 3 := Nat.pow_pos B_pos
          nlinarith [hsplit, hlow, hmul, hpos, hb_hi]
        have h1 : V n * 2 ^ s.val < B ^ 3 * 2 ^ (64 - b.val) * 2 ^ s.val :=
          Nat.mul_lt_mul_of_lt_of_le htop_bound (le_refl _)
            (by positivity)
        have h2 : B ^ 3 * 2 ^ (64 - b.val) * 2 ^ s.val ≤ B ^ 4 := by
          have hpow : 2 ^ (64 - b.val) * 2 ^ s.val ≤ B := by
            have e1 : 2 ^ (64 - b.val) * 2 ^ s.val
                = 2 ^ (64 - b.val + s.val) := by rw [← pow_add]
            have e2 : 64 - b.val + s.val ≤ 64 := by omega
            have e3 : (2 : Nat) ^ (64 - b.val + s.val) ≤ 2 ^ 64 :=
              Nat.pow_le_pow_right (by norm_num) e2
            simp [B] at e3 ⊢
            omega
          calc B ^ 3 * 2 ^ (64 - b.val) * 2 ^ s.val
              = B ^ 3 * (2 ^ (64 - b.val) * 2 ^ s.val) := by ring
          _ ≤ B ^ 3 * B := Nat.mul_le_mul_left _ hpow
          _ = B ^ 4 := by ring
        omega
      · have hVn_lt2 : V n < B ^ 3 := by
          have hpow : B ^ ndUs.val ≤ B ^ 3 := by
            apply Nat.pow_le_pow_right (by simp [B])
            omega
          omega
        have h1 : V n * 2 ^ s.val < B ^ 3 * 2 ^ 63 := by
          have h2 : V n * 2 ^ s.val ≤ V n * 2 ^ 63 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
              (by omega))
          have h3 : V n * 2 ^ 63 < B ^ 3 * 2 ^ 63 :=
            Nat.mul_lt_mul_of_lt_of_le hVn_lt2 (le_refl _)
              (by positivity)
          omega
        have h2 : B ^ 3 * 2 ^ 63 < B ^ 4 := by
          norm_num [B]
        exact lt_trans h1 h2
  obtain ⟨i4, hi4, hrest62⟩ := bind_ok_inv hrest61
  try dsimp only at hrest62
  have hi4_val : i4.val = ndUs.val - nvUs.val := (sub_ok_val hi4).1
  obtain ⟨i5, hi5, hrest63⟩ := bind_ok_inv hrest62
  try dsimp only at hrest63
  have hi5_val : i5.val = ndUs.val - nvUs.val + 1 := by
    have h5 := add_ok_val hi5
    rw [h5, hi4_val]
    rfl
  obtain ⟨iter, hiter, hrest64⟩ := bind_ok_inv hrest63
  try dsimp only at hrest64
  have hiter_eq : iter.iter.start.val = 0
      ∧ iter.iter.end.val = ndUs.val - nvUs.val + 1 := by
    have h1 := ok_inj hiter
    subst h1
    exact ⟨rfl, hi5_val⟩
  obtain ⟨⟨dividend3, quotient1⟩, houter, hrest65⟩ := bind_ok_inv hrest64
  try dsimp only at hrest65
  have houter_post : V n * 2 ^ s.val
        = V quotient1 * V divisor1 + V dividend3
      ∧ V dividend3 < V divisor1 := by
    have hspec := outer_partial divisor1 nvUs (V n * 2 ^ s.val) hnv2
      hdivisor1_zero hdivisor1_top (by rw [hVdivisor1]; exact Nat.mul_pos hVd_pos (by positivity))
      (ndUs.val - nvUs.val + 1) iter dividend2 quotient carry
      hiter_eq.1 hiter_eq.2 (by omega)
      (by rw [hVquotient]; simp [hU0])
      (by
        rw [hU0, hVdivisor1]
        have h1 : V n < B ^ ndUs.val := hVn_lt
        have h2 : B ^ (nvUs.val - 1) ≤ V d := by
          rcases hnv_or with hh|hh
          · omega
          · exact hh
        have h3 : B ^ ndUs.val
            = B ^ (nvUs.val - 1) * B ^ (ndUs.val - nvUs.val + 1) := by
          rw [← pow_add]
          congr 1
          omega
        have h4 : V n * 2 ^ s.val
            < B ^ (nvUs.val - 1) * B ^ (ndUs.val - nvUs.val + 1)
              * 2 ^ s.val :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) (le_refl _)
            (by positivity)
        have h5 : B ^ (nvUs.val - 1) * B ^ (ndUs.val - nvUs.val + 1)
              * 2 ^ s.val
            ≤ V d * 2 ^ s.val * B ^ (ndUs.val - nvUs.val + 1) := by
          have h6 : B ^ (nvUs.val - 1) * 2 ^ s.val ≤ V d * 2 ^ s.val :=
            Nat.mul_le_mul_right _ h2
          have h7 : B ^ (nvUs.val - 1) * B ^ (ndUs.val - nvUs.val + 1)
                * 2 ^ s.val
              = (B ^ (nvUs.val - 1) * 2 ^ s.val)
                * B ^ (ndUs.val - nvUs.val + 1) := by ring
          have h8 : V d * 2 ^ s.val * B ^ (ndUs.val - nvUs.val + 1)
              = (V d * 2 ^ s.val) * B ^ (ndUs.val - nvUs.val + 1) := by ring
          rw [h7, h8]
          exact Nat.mul_le_mul_right _ h6
        omega)
      (fun i hi => hWquotient i (by omega))
      (fun i hi1 hi2 => by
        rw [hdiv2_post.2.2 i hi2]
        by_cases hs0 : s.val = 0
        · simp [hs0, hnd_zero i (by omega) hi2,
            Nat.mod_eq_of_lt (W_lt n i)]
        · have hWi : W n i = 0 := hnd_zero i (by omega) hi2
          have hWi1 : W n (i - 1) = 0 :=
            hnd_zero (i - 1) (by omega) (by omega)
          simp [hWi, hs0, hWi1, show i ≠ 0 by omega])
      (fun hh => by
        rw [hcarry_val]
        simp [show ¬ (ndUs.val = 4 ∧ b.val < s.val) by omega])
      (dividend3, quotient1) houter
    exact hspec
  rw [hVdivisor1] at houter_post
  -- extract exact quotient/remainder
  obtain ⟨r0, hr0_eq, hr0_lt⟩ : ∃ r0, V n = V quotient1 * V d + r0
      ∧ r0 < V d := by
    have hdiv : 2 ^ s.val ∣ V dividend3 := by
      use V n - V quotient1 * V d
      have h1 : V quotient1 * V d ≤ V n := by
        by_contra hc
        push Not at hc
        have h2 : V n * 2 ^ s.val
            < V quotient1 * V d * 2 ^ s.val :=
          Nat.mul_lt_mul_of_lt_of_le hc (le_refl _) (by positivity)
        have h3 : V quotient1 * (V d * 2 ^ s.val)
            = V quotient1 * V d * 2 ^ s.val := by ring
        omega
      have h2 : V dividend3
          = (V n - V quotient1 * V d) * 2 ^ s.val := by
        have h3 : V quotient1 * (V d * 2 ^ s.val)
            = (V quotient1 * V d) * 2 ^ s.val := by ring
        have h4 : (V n - V quotient1 * V d) * 2 ^ s.val
            = V n * 2 ^ s.val - V quotient1 * V d * 2 ^ s.val := by
          rw [Nat.sub_mul]
        omega
      rw [h2]
      ring
    obtain ⟨r0, hr0⟩ := hdiv
    refine ⟨r0, ?_, ?_⟩
    · have h1 : V n * 2 ^ s.val
          = (V quotient1 * V d + r0) * 2 ^ s.val := by
        rw [hr0] at houter_post
        have h2 : V quotient1 * (V d * 2 ^ s.val)
            = (V quotient1 * V d) * 2 ^ s.val := by ring
        have h3 : (V quotient1 * V d + r0) * 2 ^ s.val
            = V quotient1 * V d * 2 ^ s.val + 2 ^ s.val * r0 := by ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h1
    · rw [hr0] at houter_post
      have h1 : 2 ^ s.val * r0 < 2 ^ s.val * V d := by
        have h2 : V d * 2 ^ s.val = 2 ^ s.val * V d := by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
  by_cases hrr : return_remainder
  · simp only [hrr, ↓reduceIte] at hrest65
    obtain ⟨dividend4, hdividend4, hrest66⟩ := bind_ok_inv hrest65
    try dsimp only at hrest66
    have hres := ok_inj hrest66
    injection hres with hq hr
    subst hq; subst hr
    have hdiv4_post := spec_to_ok (shift_right_spec dividend3 s hs_lt)
      hdividend4
    apply conclude (V quotient1) r0 hr0_eq hr0_lt
    constructor
    · rfl
    · rw [hdiv4_post.1]
      have h1 : V dividend3 = r0 * 2 ^ s.val := by
        have h2 : V quotient1 * (V d * 2 ^ s.val)
            = (V quotient1 * V d) * 2 ^ s.val := by ring
        have h3 : (V quotient1 * V d + r0) * 2 ^ s.val
            = V quotient1 * V d * 2 ^ s.val + r0 * 2 ^ s.val := by ring
        have h4 : V n * 2 ^ s.val
            = (V quotient1 * V d + r0) * 2 ^ s.val := by
          rw [hr0_eq]
        omega
      rw [h1]
      simp [hrr, Nat.mul_div_cancel _ (show 0 < 2 ^ s.val by positivity)]
  · simp only [hrr, ↓reduceIte] at hrest65
    have hres := ok_inj hrest65
    injection hres with hq hr
    subst hq; subst hr
    apply conclude (V quotient1) r0 hr0_eq hr0_lt
    constructor
    · rfl
    · simp [hVquotient, hrr]
end B030
theorem orca_whirlpool_math.math.u256_math.U256Muldiv.div_ok_spec
    (n d q r : orca_whirlpool_math.math.u256_math.U256Muldiv) (return_remainder : Bool)
    (h : orca_whirlpool_math.math.u256_math.U256Muldiv.div n d return_remainder =
      Aeneas.Std.Result.ok (q, r)) :
    let v : orca_whirlpool_math.math.u256_math.U256Muldiv → Nat :=
      fun x => x.items.val.foldr (fun (w : Aeneas.Std.U64) (acc : Nat) => w.val + 2 ^ 64 * acc) 0
    v q = v n / v d ∧ v r = (if return_remainder then v n % v d else 0) := by
  show B030.V q = B030.V n / B030.V d
    ∧ B030.V r = (if return_remainder then B030.V n % B030.V d else 0)
  exact B030.div_main n d q r return_remainder h
