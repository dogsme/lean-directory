import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Result ControlFlow Error
open orca_whirlpool_math math.u256_math math.u256_math.U256Muldiv math.token_math math.swap_math math.bit_math errors core.ops.control_flow core.result.Result.Insts.CoreOpsTry core.result.Result.Insts.CoreOpsTry_traitFromResidualResult core.option.Option core.convert
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
abbrev RO {α ε} (a:α):core.result.Result α ε:=core.result.Result.Ok a
abbrev RE {α ε} (e:ε):core.result.Result α ε:=core.result.Result.Err e
namespace B030
abbrev U256:=U256Muldiv
def B:Nat:=2^64
def V (x:U256):Nat :=
  x.items.val.foldr (fun (w:U64) (acc:Nat) => w.val+2^64*acc) 0
def W (x:U256) (i:Nat):Nat:=(x.items[i]!).val
theorem a0 {B vt vt2 P S V q qhat rhat s2 d0 slow:Nat}
    (hB:2 ≤ B) (hvt:1 ≤ vt) (hvtB:vt < B) (hvt2:vt2 < B) (hs2:s2 < B)
    (hP:0 < P)
    (hVlo:P*(vt*B+vt2) ≤ V)
    (hVhi:V < P*(vt*B+vt2+1))
    (hS:S=P*(d0*B+s2)+slow) (hslow:slow < P)
    (hd0:d0=qhat*vt+rhat)
    (hqV:q*V ≤ S) (hSlt:S < (q+1)*V) (hV:0 < V)
    (hqhatB:qhat < B)
    (hpass:qhat*vt2 ≤ rhat*B+s2) :
    qhat ≤ q+1:=by
  rcases Nat.lt_or_ge qhat (q+2) with h|h
  · omega
  exfalso
  obtain⟨t, ht⟩:∃ t, qhat=t+2∧q ≤ t:=⟨qhat-2, by omega, by omega⟩
  have h1:S < (t+1)*V:=by
    have:(q+1)*V≤(t+1)*V:=Nat.mul_le_mul_right V (by omega)
    omega
  have h2:(t+1)*V < (t+1)*(P*(vt*B+vt2+1)) :=
    (Nat.mul_lt_mul_left (by omega:0 < t+1)).mpr hVhi
  have h3:P*(d0*B+s2) < P*((t+1)*(vt*B+vt2+1)):=by
    have e1:(t+1)*(P*(vt*B+vt2+1))=P*((t+1)*(vt*B+vt2+1)):=by grind
    omega
  have h4:d0*B+s2 < (t+1)*(vt*B+vt2+1) :=
    Nat.lt_of_mul_lt_mul_left h3
  have e2:(t+1)*(vt*B+vt2+1)=(t+1)*(vt*B)+(t+1)*vt2+(t+1):=by grind
  have e3:d0*B=(t+1)*(vt*B)+vt*B+rhat*B:=by
    rw[hd0,ht.1]; grind
  have e4:qhat*vt2=(t+1)*vt2+vt2:=by rw[ht.1]; grind
  have hvtB':B ≤ vt*B:=by
    calc B=1*B:=by grind
    _ ≤ vt*B:=Nat.mul_le_mul_right B hvt
  omega
theorem a1 {B vt vt2 P S V q qhat rhat s2 d0 slow:Nat}
    (hB:2 ≤ B) (hvt:1 ≤ vt) (hvtB:vt < B) (hvt2:vt2 < B) (hs2:s2 < B)
    (hP:0 < P)
    (hVlo:P*(vt*B+vt2) ≤ V)
    (hVhi:V < P*(vt*B+vt2+1))
    (hS:S=P*(d0*B+s2)+slow) (hslow:slow < P)
    (hd0:d0=qhat*vt+rhat)
    (hqV:q*V ≤ S) (hSlt:S < (q+1)*V) (hV:0 < V)
    (hqhatB:qhat ≤ B)
    (hrhat:B ≤ rhat) :
    qhat ≤ q+1:=by
  rcases Nat.lt_or_ge qhat (q+2) with h|h
  · omega
  exfalso
  obtain⟨t, ht⟩:∃ t, qhat=t+2∧q ≤ t:=⟨qhat-2, by omega, by omega⟩
  have h1:S < (t+1)*V:=by
    have:(q+1)*V≤(t+1)*V:=Nat.mul_le_mul_right V (by omega)
    omega
  have h2:(t+1)*V < (t+1)*(P*(vt*B+vt2+1)) :=
    (Nat.mul_lt_mul_left (by omega:0 < t+1)).mpr hVhi
  have h3:P*(d0*B+s2) < P*((t+1)*(vt*B+vt2+1)):=by
    have e1:(t+1)*(P*(vt*B+vt2+1))=P*((t+1)*(vt*B+vt2+1)):=by grind
    omega
  have h4:d0*B+s2 < (t+1)*(vt*B+vt2+1) :=
    Nat.lt_of_mul_lt_mul_left h3
  have e2:(t+1)*(vt*B+vt2+1)=(t+1)*(vt*B)+(t+1)*vt2+(t+1):=by grind
  have e3:d0*B=(t+1)*(vt*B)+vt*B+rhat*B:=by
    rw[hd0,ht.1]; grind
  have hvtB':B ≤ vt*B:=by
    calc B=1*B:=by grind
    _ ≤ vt*B:=Nat.mul_le_mul_right B hvt
  have hrB:B*B ≤ rhat*B:=Nat.mul_le_mul_right B hrhat
  have hprod:(t+1)*vt2≤(B-1)*(B-1):=by
    apply Nat.mul_le_mul <;> omega
  have e5:(B-1)*(B-1)+2*B=B*B+1:=by
    cases B with
    | zero => omega
    | succ n => simp[Nat.succ_mul,Nat.mul_succ]; omega
  omega
theorem a2 {B vt vt2 P S V q s2 d0 slow:Nat}
    (hB:2 ≤ B) (hvt:0 < vt) (hvt2:vt2 < B) (hs2:s2 < B)
    (hP:0 < P)
    (hVlo:P*(vt*B+vt2) ≤ V)
    (hS:S=P*(d0*B+s2)+slow) (hslow:slow < P)
    (hqV:q*V ≤ S) :
    q ≤ d0/vt:=by
  have h1:q*(P*(vt*B)) ≤ S:=by
    have a:P*(vt*B) ≤ V:=by
      have:P*(vt*B) ≤ P*(vt*B+vt2):=Nat.mul_le_mul_left P (by omega)
      omega
    calc q*(P*(vt*B)) ≤ q*V:=Nat.mul_le_mul_left q a
    _ ≤ S:=hqV
  have h2:S < P*B*(d0+1):=by
    have a:P*(d0*B+s2)+slow < P*(d0*B+s2)+P:=by omega
    have b:P*(d0*B+s2)+P ≤ P*B*(d0+1):=by
      have c:d0*B+s2+1 ≤ B*(d0+1):=by
        have e:B*(d0+1)=d0*B+B:=by grind
        omega
      calc P*(d0*B+s2)+P=P*(d0*B+s2+1):=by grind
      _ ≤ P*(B*(d0+1)):=Nat.mul_le_mul_left P c
      _=P*B*(d0+1):=by grind
    omega
  have h3:q*vt < d0+1:=by
    rcases Nat.lt_or_ge (q*vt) (d0+1) with hc|hc
    · exact hc
    exfalso
    have a:(d0+1)*(P*B)≤(q*vt)*(P*B):=Nat.mul_le_mul_right (P*B) hc
    have e1:q*(P*(vt*B))=(q*vt)*(P*B):=by grind
    have e2:P*B*(d0+1)=(d0+1)*(P*B):=by grind
    omega
  rw[Nat.le_div_iff_mul_le hvt];omega
theorem a3 {B vt vt2 P S V q qhat rhat s2 d0 slow:Nat}
    (hB:2 ≤ B) (hvt:0 < vt) (hP:0 < P)
    (hVlo:P*(vt*B+vt2) ≤ V)
    (hS:S=P*(d0*B+s2)+slow) (hslow:slow < P)
    (hd0:d0=qhat*vt+rhat)
    (hqV:q*V ≤ S) (hSlt:S < (q+1)*V) (hV:0 < V)
    (hfail:rhat*B+s2 < qhat*vt2) :
    q < qhat:=by
  have hSV:S < qhat*V:=by
    have a:qhat*(P*(vt*B+vt2)) ≤ qhat*V:=Nat.mul_le_mul_left qhat hVlo
    have e1:qhat*(P*(vt*B+vt2))=P*(qhat*vt*B+qhat*vt2):=by
      rw[Nat.mul_left_comm,Nat.left_distrib,← Nat.mul_assoc,Nat.mul_add]
    have hd:d0*B=qhat*vt*B+rhat*B:=by rw[hd0,Nat.add_mul]
    have b:P*(d0*B+s2)+P ≤ P*(qhat*vt*B+qhat*vt2):=by
      have c:d0*B+s2+1 ≤ qhat*vt*B+qhat*vt2:=by omega
      calc P*(d0*B+s2)+P=P*(d0*B+s2+1):=by grind
      _ ≤ P*(qhat*vt*B+qhat*vt2):=Nat.mul_le_mul_left P c
    omega
  rcases Nat.lt_or_ge q qhat with hc|hc
  · exact hc
  exfalso
  have:qhat*V ≤ q*V:=Nat.mul_le_mul_right V hc
  omega
theorem a4 {B vt d0:Nat} (hB:2 ≤ B) (hvt:B≤2*vt) (hvtB:vt < B)
    (hd0:d0 ≤ vt*B+(B-1)):d0/vt ≤ B+1:=by
  have hvtpos:0 < vt:=by omega
  rw[Nat.div_le_iff_le_mul_add_pred hvtpos]
  have e2:vt*(B+1)=vt*B+vt:=by rw[Nat.mul_add,Nat.mul_one]
  omega
theorem a5 {B word v K t tlo Knext:Nat}
    (hB:4 ≤ B) (hw:word < B) (hv:v < B) (hK:K≤1)
    (ht:t=(word+v+K)%(B*B)) (htlo:tlo=t%B) (hKnext:Knext=t/B) :
    word+v+K=tlo+B*Knext∧Knext≤1∧t=word+v+K:=by
  have hBB:2*B+1 ≤ B*B:=by
    have h1:B*4 ≤ B*B:=Nat.mul_le_mul_left B (by omega)
    have h3:B*4=4*B:=by grind
    have h2:2*B=B*2:=by grind
    omega
  have ht':t=word+v+K:=by
    rw[ht]; exact Nat.mod_eq_of_lt (by omega)
  refine⟨?_,?_,ht'⟩
  · rw[htlo,hKnext,ht'];exact (Nat.mod_add_div (word+v+K) B).symm
  · rw[hKnext,ht']
    have hlt:(word+v+K)/B < 2:=by
      rw[Nat.div_lt_iff_lt_mul (by omega:0 < B)]
      have e:2*B=B+B:=by grind
      omega
    omega
theorem a6 {B qhat v word K p plo phi t tlo thi Knext:Nat}
    (hB:4 ≤ B) (hq:qhat < B) (hv:v < B) (hw:word < B) (hK:K < B)
    (hp_eq:p=qhat*v) (hplo_eq:plo=p%B) (hphi_eq:phi=p/B)
    (ht_eq:t=((word+(B*B-K))%(B*B)+(B*B-plo))%(B*B))
    (htlo_eq:tlo=t%B) (hthi_eq:thi=t/B)
    (hKnext_eq:Knext=(phi+(B-thi))%B) :
    (word:Int)-K-p=tlo-B*Knext∧Knext < B:=by
  have hplo:plo < B:=by rw[hplo_eq]; exact Nat.mod_lt _ (by omega)
  have hp:p=plo+B*phi:=by
    rw[hplo_eq,hphi_eq]; exact (Nat.mod_add_div p B).symm
  have hphi:phi ≤ B-2:=by
    have h1:p≤(B-1)*(B-1):=by
      rw[hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
    have h2:(B-1)*(B-1) < B*(B-1):=by
      have e:B*(B-1)=(B-1)*(B-1)+(B-1):=by
        cases B with
        | zero => omega
        | succ n => simp[Nat.succ_mul,Nat.mul_succ]
      omega
    rcases Nat.lt_or_ge phi (B-1) with h|h
    · omega
    exfalso
    have h3:B*(B-1) ≤ B*phi:=Nat.mul_le_mul_left B h
    omega
  have hBB:B ≤ B*B:=by
    calc B=B*1:=by grind
    _ ≤ B*B:=Nat.mul_le_mul_left B (by omega)
  have h2BB:2*B ≤ B*B:=by
    calc 2*B=B*2:=by grind
    _ ≤ B*B:=Nat.mul_le_mul_left B (by omega)
  have ht:t=if K+plo ≤ word then word-K-plo
      else word+B*B-K-plo:=by
    rw[ht_eq]
    by_cases hc:K+plo ≤ word
    · rw[if_pos hc]
      have e1:(word+(B*B-K))%(B*B)=word-K:=by
        have e:word+(B*B-K)=(word-K)+B*B:=by omega
        rw[e,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
      rw[e1]
      have e2:word-K+(B*B-plo)=(word-K-plo)+B*B:=by omega
      rw[e2,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
    · rw[if_neg hc]
      by_cases hKw:K ≤ word
      · have e1:(word+(B*B-K))%(B*B)=word-K:=by
          have e:word+(B*B-K)=(word-K)+B*B:=by omega
          rw[e,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
        rw[e1]
        have e2:word-K+(B*B-plo)=word+B*B-K-plo:=by omega
        rw[e2];apply Nat.mod_eq_of_lt; omega
      · have e1:(word+(B*B-K))%(B*B)=word+B*B-K:=by
          have e:word+(B*B-K)=word+B*B-K:=by omega
          rw[e]; apply Nat.mod_eq_of_lt; omega
        rw[e1]
        have e2:word+B*B-K+(B*B-plo) = (word+B*B-K-plo)+B*B:=by omega
        rw[e2,Nat.add_mod_right];apply Nat.mod_eq_of_lt; omega
  by_cases hc:K+plo ≤ word
  · have ht':t=word-K-plo:=by rw[ht,if_pos hc]
    have htlo:tlo=word-K-plo:=by
      rw[htlo_eq,ht']; exact Nat.mod_eq_of_lt (by omega)
    have hthi:thi=0:=by
      rw[hthi_eq,ht']; exact Nat.div_eq_of_lt (by omega)
    have hKnext:Knext=phi:=by
      rw[hKnext_eq,hthi]
      have e:phi+(B-0)=phi+B:=by omega
      rw[e,Nat.add_mod_right];exact Nat.mod_eq_of_lt (by omega)
    constructor
    · rw[htlo,hKnext]; omega
    · rw[hKnext]; omega
  · by_cases hc2:K+plo ≤ word+B
    · have ht':t=word+B*B-K-plo:=by rw[ht,if_neg hc]
      have e_t:t=(B-1)*B+(word+B-K-plo):=by
        rw[ht']
        have e:(B-1)*B=B*B-B:=by
          cases B with
          | zero => omega
          | succ n => simp[Nat.succ_mul,Nat.mul_succ]
        omega
      have htlo:tlo=word+B-K-plo:=by
        rw[htlo_eq,e_t,Nat.add_comm ((B-1)*B) _,Nat.add_mul_mod_self_right];exact Nat.mod_eq_of_lt (by omega)
      have hthi:thi=B-1:=by
        rw[hthi_eq,e_t,Nat.add_comm ((B-1)*B) _, Nat.add_mul_div_right _ _ (by omega:0 < B)]
        have:(word+B-K-plo)/B=0:=Nat.div_eq_of_lt (by omega)
        omega
      have hKnext:Knext=phi+1:=by
        rw[hKnext_eq,hthi]
        have e:phi+(B-(B-1))=phi+1:=by omega
        rw[e]; exact Nat.mod_eq_of_lt (by omega)
      constructor
      · rw[htlo,hKnext]
        have e:B*(phi+1)=B*phi+B:=by grind
        omega
      · rw[hKnext]; omega
    · have hphi3:phi ≤ B-3:=by
        rcases Nat.lt_or_ge phi (B-2) with h|h
        · omega
        exfalso
        have hphi_eq2:phi=B-2:=by omega
        have hp_ge:B*(B-2) ≤ p:=by
          have hle:B*phi ≤ p:=by omega
          rw[hphi_eq2] at hle; exact hle
        have hq_eq:qhat=B-1:=by
          rcases Nat.lt_or_ge qhat (B-1) with h1|h1
          · exfalso
            have h2:p≤(B-2)*(B-1):=by
              rw[hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
            have e:B*(B-2)=(B-2)*(B-1)+(B-2):=by
              cases B with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ m => simp[Nat.succ_mul,Nat.mul_succ]
            omega
          · omega
        have hv_eq:v=B-1:=by
          rcases Nat.lt_or_ge v (B-1) with h1|h1
          · exfalso
            have h2:p≤(B-1)*(B-2):=by
              rw[hp_eq]; exact Nat.mul_le_mul (by omega) (by omega)
            have e:B*(B-2)=(B-1)*(B-2)+(B-2):=by
              cases B with
              | zero => omega
              | succ n =>
                cases n with
                | zero => omega
                | succ m => simp[Nat.succ_mul,Nat.mul_succ]
            omega
          · omega
        have hplo1:plo=1:=by
          have e:p=(B-2)*B+1:=by
            rw[hp_eq,hq_eq,hv_eq]
            cases B with
            | zero => omega
            | succ n =>
              cases n with
              | zero => omega
              | succ m => simp[Nat.succ_mul,Nat.mul_succ]; grind
          rw[hplo_eq,e,Nat.add_comm ((B-2)*B) 1,Nat.add_mul_mod_self_right];exact Nat.mod_eq_of_lt (by omega)
        omega
      have ht':t=word+B*B-K-plo:=by rw[ht,if_neg hc]
      have e_t:t=(B-2)*B+(word+2*B-K-plo):=by
        rw[ht']
        have e:(B-2)*B=B*B-2*B:=by
          cases B with
          | zero => omega
          | succ n =>
            cases n with
            | zero => omega
            | succ m => simp[Nat.succ_mul,Nat.mul_succ]; grind
        have h2BB:2*B ≤ B*B:=by
          calc 2*B=B*2:=by grind
          _ ≤ B*B:=Nat.mul_le_mul_left B (by omega)
        omega
      have htlo:tlo=word+2*B-K-plo:=by
        rw[htlo_eq,e_t,Nat.add_comm ((B-2)*B) _,Nat.add_mul_mod_self_right];exact Nat.mod_eq_of_lt (by omega)
      have hthi:thi=B-2:=by
        rw[hthi_eq,e_t,Nat.add_comm ((B-2)*B) _, Nat.add_mul_div_right _ _ (by omega:0 < B)]
        have:(word+2*B-K-plo)/B=0:=Nat.div_eq_of_lt (by omega)
        omega
      have hKnext:Knext=phi+2:=by
        rw[hKnext_eq,hthi]
        have e:phi+(B-(B-2))=phi+2:=by omega
        rw[e]; exact Nat.mod_eq_of_lt (by omega)
      constructor
      · rw[htlo,hKnext]
        have e:B*(phi+2)=B*phi+2*B:=by grind
        omega
      · rw[hKnext]; omega
theorem a7 (x:U256):x.items.val.length=4:=by
  have h:=x.items.property
  simpa using h
theorem a8 (x:U256) :
    ∃ a b c d:U64, x.items.val=[a, b, c, d]:=by
  have h:=a7 x
  match h':x.items.val with
  | [a,b,c,d] => exact⟨a,b,c,d,rfl⟩
  | [] => simp[h'] at h
  | [_] => simp[h'] at h
  | [_,_] => simp[h'] at h
  | [_,_,_] => simp[h'] at h
  | _ :: _ :: _ :: _ :: _ :: _ => simp[h'] at h
theorem V_eq (x:U256) :
    V x=W x 0+B*W x 1+B^2*W x 2+B^3*W x 3:=by
  obtain⟨a,b,c,d,h⟩:=a8 x
  simp[V,W,B,h];ring
theorem W_lt (x:U256) (i:Nat):W x i < B:=by
  have h:=(x.items[i]!).hBounds
  simp[W,B] at h ⊢;exact h
theorem a9 {α β:Type} {m:Result α} {f:α → Result β} {y:β}
    (h:m >>= f=Result.ok y) :
    ∃ x, m=Result.ok x∧f x=Result.ok y:=by
  cases m with
  | ret x => exact⟨x,rfl,by simpa using h⟩
  | vis e k => simp[Std.bind] at h
  | div => simp[Std.bind] at h
theorem a10 {α:Type} {m:Result α} {p:α → Prop} {x:α}
    (hspec:m ⦃ y => p y ⦄) (h:m=Result.ok x):p x:=by
  rw[h] at hspec;simpa using hspec
theorem a11 {α:Type} {a b:α}
    (h:Result.ok a=Result.ok b):a=b:=by
  have h2:=congrArg Result.match h
  simp only[Result.match.ok] at h2
  injection h2 with h3
theorem a12 (x:U256) :
    copy x ⦃ y => y=x ⦄:=by
  unfold copy;step*;rw[to_slice_mut_back_post,s2_post,s1_post]
  cases x
  simp[Std.Array.from_slice,Std.Array.to_slice]
theorem a13 (x:U256) (i:Usize) (hi:i.val < 4) :
    get_word x i ⦃ r => r.val=W x i.val ⦄:=by
  unfold get_word W
  have _:=@a12
  step*;simp_all [a7]
theorem a14 (x:U256) (i:Usize) (hi:i.val < 4) :
    get_word_u128 x i ⦃ r => r.val=W x i.val ⦄:=by
  unfold get_word_u128 W
  have _:=@a12
  have _:=@a13
  step*;simp_all [a7]
theorem a15 (x:U256) (i:Usize) (hi:i.val < 4) (y:U64) :
    update_word x i y ⦃ z =>
      W z i.val=y.val ∧
      (∀ j, j ≠ i.val → W z j=W x j) ∧
      V z+W x i.val*B^i.val=V x+y.val*B^i.val ⦄:=by
  unfold update_word
  have _:=@a12
  have _:=@a13
  have _:=@a14
  step*
  have hlen:x.items.length=4:=a7 x
  have hWi:W { items:=a } i.val=y.val:=by
    simp[W,a_post,hlen,hi]
  have hW:∀ j, j ≠ i.val → W { items:=a } j=W x j:=by
    intro j hj;simp[W,a_post,hj]
  refine⟨hWi,hW,?_⟩;rw[V_eq,V_eq]
  have hi4:i.val=0∨i.val=1∨i.val=2∨i.val=3:=by omega
  rcases hi4 with h|h|h|h <;> rw[h] at hWi <;> simp[h,hWi,hW] <;> ring
def seg (x:U256) (j i:Nat):Nat :=
  ∑ t ∈ Finset.range i,W x (j+t)*B^t
theorem a16 (x:U256) (j:Nat):seg x j 0=0:=by simp[seg]
theorem a17 (x:U256) (j i:Nat) :
    seg x j (i+1)=seg x j i+W x (j+i)*B^i:=by
  simp[seg,Finset.sum_range_succ]
theorem a18 (x:U256) (j i:Nat):seg x j i < B^i:=by
  induction i with
  | zero => rw[a16]; simp only[pow_zero]; omega
  | succ i ih =>
    rw[a17]
    have hW:=W_lt x (j+i)
    have hB:0 < B:=by unfold B; positivity
    have h1:W x (j+i)*B^i≤(B-1)*B^i :=
      Nat.mul_le_mul_right _ (by omega)
    have h2:(B-1)*B^i+B^i=B^(i+1):=by
      have e:(B-1)*B^i+B^i=((B-1)+1)*B^i:=by ring
      rw[e,Nat.sub_add_cancel (by omega:1 ≤ B),pow_succ]; ring
    omega
theorem a19 (x:U256) (j i k:Nat) :
    seg x j (i+k)=seg x j i+B^i*seg x (j+i) k:=by
  induction k with
  | zero => simp[seg]
  | succ k ih =>
    have e1:i+(k+1)=(i+k)+1:=by omega
    rw[e1,a17,ih,a17]
    have e2:j+(i+k)=(j+i)+k:=by omega
    rw[e2];ring
theorem a20 (x:U256):V x=seg x 0 4:=by
  rw[V_eq];simp[seg,Finset.sum_range_succ];ring
theorem V_lt (x:U256):V x < B^4:=by
  rw[a20];exact a18 x 0 4
theorem a21 {x y:U256} {j i:Nat}
    (h:∀ t, t < i → W x (j+t)=W y (j+t)) :
    seg x j i=seg y j i:=by
  unfold seg;apply Finset.sum_congr rfl;intro t ht;simp at ht;rw[h t ht]
theorem a22:0 < B:=by unfold B; positivity
theorem B_ge:2 ≤ B:=by unfold B; norm_num
theorem a23 (x:U256) (j i:Nat) :
    seg x j (i+1)=W x j+B*seg x (j+1) i:=by
  have h:=a19 x j 1 i
  have h1:seg x j 1=W x j:=by simp[seg]
  rw[h1] at h
  have e:1+i=i+1:=by omega
  rw[e] at h;simpa using h
theorem a24 {x:U256} {j i:Nat}
    (h:∀ t, t < i → W x (j+t)=0):seg x j i=0:=by
  unfold seg;apply Finset.sum_eq_zero;intro t ht;simp at ht;rw[h t ht];simp
theorem a25 {x:U256} {m:Nat} (hm:m≤4)
    (h:∀ i, m ≤ i → i < 4 → W x i=0):V x=seg x 0 m:=by
  rw[a20]
  have e:(4:Nat)=m+(4-m):=by omega
  conv_lhs => rw[e]
  rw[a19]
  have hz:seg x m (4-m)=0:=by
    apply a24;intro t ht;apply h <;> omega
  simp[hz]
theorem a26 {x:U256} {m:Nat} (hm:m≤4)
    (h:∀ i, m ≤ i → i < 4 → W x i=0):V x < B^m:=by
  rw[a25 hm h];exact a18 x 0 m
theorem a27 {x:U256} {m:Nat} (hm:1 ≤ m) (hm4:m≤4)
    (h:∀ i, m ≤ i → i < 4 → W x i=0) (hne:W x (m-1)≠0) :
    B^(m-1) ≤ V x:=by
  rw[a25 hm4 h]
  have hseg:seg x 0 m=seg x 0 (m-1)+W x (m-1)*B^(m-1):=by
    have h1:=a17 x 0 (m-1)
    have e:m-1+1=m:=by omega
    rw[e] at h1;simpa using h1
  rw[hseg]
  have h1:B^(m-1) ≤ W x (m-1)*B^(m-1):=by
    have h2:1*B^(m-1) ≤ W x (m-1)*B^(m-1) :=
      Nat.mul_le_mul_right _ (by omega)
    simpa using h2
  omega
theorem a28 {x:U256}
    (h:∀ i, i < 4 → W x i=0):V x=0:=by
  rw[V_eq,h 0 (by norm_num),h 1 (by norm_num),h 2 (by norm_num),
    h 3 (by norm_num)]
  simp
theorem a29 (x:U256) (i:Nat) (hi:i < 4) :
    W x i=(x.items.val[i]'(by rw[a7]; exact hi)).val:=by
  unfold W;simp[a7,hi]
theorem a30
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize)) :
    core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator
        core.iter.range.StepUsize) iter
    ⦃ r =>
      if iter.iter.start.val < iter.iter.end.val then ∃ i, r.1=some i∧i.val+1=iter.iter.end.val ∧ r.2.iter.start=iter.iter.start ∧ r.2.iter.end.val+1=iter.iter.end.val
      else r.1=none∧r.2=iter ⦄:=by
  unfold core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
  have h_lt:∀ a b:Usize,
      (core.iter.range.StepUsize).partialOrdInst.lt a b = ok (decide (a.val < b.val)):=by
    intro a b
    rfl
  by_cases hlt:iter.iter.start.val < iter.iter.end.val
  · simp only[hlt,if_true];unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back;simp only[bind_ok,h_lt,hlt,decide_true,↓reduceIte,
      core.iter.range.StepUsize,core.iter.range.UScalarStep,
      core.iter.range.UScalarStep.backward_checked,
      show (1#usize).val ≤ iter.iter.end.val from by simp; omega,↓reduceDIte,
      bind_ok,core.cmp.impls.PartialOrdUsize.lt,hlt]
    refine (WP.spec_ok _).mpr ?_;refine⟨_,rfl,by simp only[UScalar.ofNatCore_val_eq]; omega,rfl,
      by simp only[UScalar.ofNatCore_val_eq]; omega⟩
  · simp only[hlt,if_false];unfold core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back;simp only[bind_ok,h_lt,
      show ¬ (iter.iter.start.val < iter.iter.end.val) from hlt,
      decide_false,Bool.false_eq_true,↓reduceIte]
    refine (WP.spec_ok _).mpr ?_;exact⟨rfl,rfl⟩
theorem a31 (w:U64) (hw:w.val≠0) :
    (core.num.U64.leading_zeros w).val < 64 ∧
    2^(63-(core.num.U64.leading_zeros w).val) ≤ w.val ∧
    w.val < 2^(64-(core.num.U64.leading_zeros w).val):=by
  have hbv:w.bv≠0:=by
    intro hb;apply hw
    have h1:w.val=w.bv.toNat:=rfl
    rw[h1,hb]
    rfl
  have hlog_le:Nat.log 2 w.val≤63:=by
    by_contra hc
    push_neg at hc
    have h1:2^64≤2^Nat.log 2 w.val :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have h2:2^Nat.log 2 w.val ≤ w.val :=
      Nat.pow_log_le_self 2 (by omega)
    have h3:=w.hBounds
    simp at h3;omega
  have hval:(core.num.U64.leading_zeros w).val
      = 64-Nat.log 2 w.val-1:=by
    simp only[core.num.U64.leading_zeros,Aeneas.Std.BitVec.leadingZeros,
      hbv,if_false]
    have hlt:64-Nat.log 2 w.bv.toNat-1 < 2^32:=by
      have e:w.bv.toNat=w.val:=rfl
      omega
    have hlt2:64-Nat.log 2 w.val-1 < 2^32:=by omega
    show (64-Nat.log 2 w.val-1)%2^32=64-Nat.log 2 w.val-1
    exact Nat.mod_eq_of_lt hlt2
  have hpow1:2^Nat.log 2 w.val ≤ w.val:=Nat.pow_log_le_self 2 (by omega)
  have hpow2:w.val < 2^(Nat.log 2 w.val+1) :=
    Nat.lt_pow_succ_log_self (by norm_num) w.val
  rw[hval];constructor
  · omega
  constructor
  · have e:63-(64-Nat.log 2 w.val-1)=Nat.log 2 w.val:=by omega
    rw[e];exact hpow1
  · have e:64-(64-Nat.log 2 w.val-1)=Nat.log 2 w.val+1:=by omega
    rw[e];exact hpow2
theorem a32 {a b q r:Nat} (hb:0 < b)
    (h:a=q*b+r) (hr:r < b):a/b=q∧a%b=r:=by
  constructor
  · apply Nat.div_eq_of_lt_le
    · omega
    · have e:(q+1)*b=q*b+b:=by ring
      omega
  · rw[h]
    have e:q*b+r=r+q*b:=by ring
    rw[e,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt hr]
theorem a33 {a s:Nat} (hs:s < 64) :
    a*2^s=(a*2^s)%B+B*(a/2^(64-s)):=by
  have hpow:2^(64-s)*2^s=B:=by
    rw[← pow_add]
    have e:64-s+s=64:=by omega
    rw[e]
    rfl
  have hdiv:=Nat.div_add_mod a (2^(64-s))
  have hmod:a%2^(64-s) < 2^(64-s) :=
    Nat.mod_lt _ (by positivity)
  have hlt:(a%2^(64-s))*2^s < B:=by
    have h1:(a%2^(64-s))*2^s < 2^(64-s)*2^s :=
      Nat.mul_lt_mul_of_lt_of_le hmod (le_refl _) (by positivity)
    omega
  have heq:a*2^s=(a%2^(64-s))*2^s+B*(a/2^(64-s)):=by
    have h2:a*2^s
        = (a/2^(64-s)*2^(64-s)+a%2^(64-s))*2^s:=by
      have hd:a/2^(64-s)*2^(64-s)+a%2^(64-s)=a:=by
        have h3:=Nat.div_add_mod a (2^(64-s))
        have e:a/2^(64-s)*2^(64-s) = 2^(64-s)*(a/2^(64-s)):=by ring
        omega
      rw[hd]
    rw[h2]
    have h3:a/2^(64-s)*2^(64-s)*2^s
        = B*(a/2^(64-s)):=by
      calc a/2^(64-s)*2^(64-s)*2^s
          = (a/2^(64-s))*(2^(64-s)*2^s):=by ring
      _=B*(a/2^(64-s)):=by rw[hpow]; ring
    have h4:(a/2^(64-s)*2^(64-s)+a%2^(64-s))*2^s
        = a/2^(64-s)*2^(64-s)*2^s + (a%2^(64-s))*2^s:=by ring
    omega
  rw[heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
theorem a34 {x y:U256} {s:Nat} (hs:s < 64)
    (hw:∀ i, i < 4 → W y i =
      (W x i*2^s)%B+(if i=0∨s=0 then 0
        else W x (i-1)/2^(64-s))) :
    V y=(V x*2^s)%B^4:=by
  by_cases hs0:s=0
  · subst hs0;simp at hw
    have hV:V y=V x:=by
      rw[V_eq,V_eq,hw 0 (by norm_num),hw 1 (by norm_num), hw 2 (by norm_num),hw 3 (by norm_num)];simp[Nat.mod_eq_of_lt (W_lt x 0),Nat.mod_eq_of_lt (W_lt x 1), Nat.mod_eq_of_lt (W_lt x 2),Nat.mod_eq_of_lt (W_lt x 3)]
    rw[hV];simp[Nat.mod_eq_of_lt (V_lt x)]
  have e0:=a33 (a:=W x 0) hs
  have e1:=a33 (a:=W x 1) hs
  have e2:=a33 (a:=W x 2) hs
  have e3:=a33 (a:=W x 3) hs
  have hsum:V x*2^s=V y+(W x 3/2^(64-s))*B^4:=by
    rw[V_eq,V_eq,hw 0 (by norm_num),hw 1 (by norm_num),
      hw 2 (by norm_num),hw 3 (by norm_num)]
    simp[hs0];grind
  rw[hsum,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (V_lt y)]
theorem a35 {x y:U256} {s:Nat} (hs:0 < s) (hs64:s < 64)
    (hw:∀ i, i < 3 → W y i =
      W x i/2^s+(W x (i+1)%2^s)*2^(64-s))
    (hw3:W y 3=W x 3/2^s) :
    V y=V x/2^s:=by
  have hpow:2^(64-s)*2^s=B:=by
    rw[← pow_add]
    have e:64-s+s=64:=by omega
    rw[e]
    rfl
  have mk_e:∀ a:Nat, a=2^s*(a/2^s)+a%2^s:=by
    intro a
    have h:=Nat.div_add_mod a (2^s)
    have e:a/2^s*2^s=2^s*(a/2^s):=by ring
    omega
  have e0:=mk_e (W x 0)
  have e1:=mk_e (W x 1)
  have e2:=mk_e (W x 2)
  have e3:=mk_e (W x 3)
  have hsum:V x=V y*2^s+W x 0%2^s:=by
    rw[V_eq,V_eq,hw 0 (by norm_num),hw 1 (by norm_num),
      hw 2 (by norm_num),hw3]
    simp;grind
  have hmod:W x 0%2^s < 2^s:=Nat.mod_lt _ (by positivity)
  have h:=a32 (b:=2^s) (q:=V y) (r:=W x 0%2^s)
    (by positivity) hsum hmod
  rw[h.1]
theorem a36:U64_RESOLUTION.val=64:=by unfold U64_RESOLUTION; rfl
theorem a37:NUM_WORDS.val=4:=by unfold NUM_WORDS; rfl
theorem a38 (x k:Nat):x &&& (2^k-1)=x%2^k:=by
  apply Nat.eq_of_testBit_eq;intro i;simp[Nat.testBit_and]
theorem a39 (x:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x
      ⦃ r => r.val=x.val%B ⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128
    U64_MAX
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  step*
  have hcast:(UScalar.cast .U128 core.num.U64.MAX).val=2^64-1:=by
    first|rfl|decide|scalar_tac|simp[core.num.U64.MAX]
  simp only[UScalar.val_and,hcast,a38,B]
theorem a40 (x:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x
      ⦃ r => r.val=x.val/B ⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128
    U64_RESOLUTION
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  step*;simp_all [B,Nat.shiftRight_eq_div_pow]
theorem a41 (x:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x
      ⦃ r => r.val=x.val%B ⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo
    U64_MAX
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  step*
  have hcast:(UScalar.cast .U128 core.num.U64.MAX).val=2^64-1:=by
    first|rfl|decide|scalar_tac|simp[core.num.U64.MAX]
  have h1:i1.val=x.val%B:=by
    simp only[i1_post,UScalar.val_and,hcast,a38,B]
  simp[h1,B]
theorem a42 (x:U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x
      ⦃ r => r.val=x.val/B ⦄:=by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi
    U64_RESOLUTION
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  step*;simp_all [B,Nat.shiftRight_eq_div_pow,UScalar.cast_val_eq];scalar_tac
theorem a43 {a b:Nat} (hb:b < 2^64) :
    a*2^64 ||| b=a*2^64+b:=by
  rw[show a*2^64=a <<< 64 by simp[Nat.shiftLeft_eq,Nat.mul_comm],
    ← Nat.shiftLeft_add_eq_or_of_lt hb a]
theorem a44 (hi lo:U64) :
    hi_lo hi lo ⦃ r => r.val=hi.val*B+lo.val ⦄:=by
  unfold hi_lo U64_RESOLUTION
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  step*
  have h1:(i1:Nat)=hi.val*B:=by
    rw[i1_post,i_post];simp only[U64.cast_U128_val_eq,Nat.shiftLeft_eq];rw[Nat.mod_eq_of_lt]
    · rfl
    · have hsize:U128.size=2^128:=by simp[U128.size,U128.numBits]
      rw[hsize]
      have hhi:hi.val < 2^64:=by scalar_tac
      nlinarith
  have h2:(i2:Nat)=lo.val:=by
    rw[i2_post]; simp
  rw[UScalar.val_or,h1,h2];show hi.val*2^64 ||| lo.val=hi.val*B+lo.val;rw[a43 (by scalar_tac)]
  rfl
theorem a45 {a b:Nat} (ha:a < B) (hb:b < B) :
    a*b < B*B:=by
  apply Nat.mul_lt_mul_of_lt_of_le ha (le_of_lt hb) a22
theorem a46 {a b:Nat} (ha:a < B) (hb:b < B) :
    a*b ≤ U128.max:=by
  have h:=a45 ha hb
  have hBB:B*B=2^128:=by simp[B]
  have hmax:U128.max=2^128-1:=by norm_num [U128.max,U128.numBits]
  omega
theorem a33' {a s:Nat} (hs:s < 64) :
    (a*2^s)%B=(a%2^(64-s))*2^s:=by
  have h:=a33 (a:=a) hs
  have hlt:(a%2^(64-s))*2^s < B:=by
    have hmod:a%2^(64-s) < 2^(64-s) :=
      Nat.mod_lt _ (by positivity)
    have hpow:2^(64-s)*2^s=B:=by
      rw[← pow_add]
      have e:64-s+s=64:=by omega
      rw[e]; rfl
    have h1:(a%2^(64-s))*2^s < 2^(64-s)*2^s :=
      Nat.mul_lt_mul_of_lt_of_le hmod (le_refl _) (by positivity)
    omega
  have heq:a*2^s=(a%2^(64-s))*2^s
      + B*(a/2^(64-s)):=by
    have hd:a/2^(64-s)*2^(64-s)+a%2^(64-s)=a:=by
      have h3:=Nat.div_add_mod a (2^(64-s))
      have e:a/2^(64-s)*2^(64-s) = 2^(64-s)*(a/2^(64-s)):=by ring
      omega
    have hpow:2^(64-s)*2^s=B:=by
      rw[← pow_add]
      have e:64-s+s=64:=by omega
      rw[e]; rfl
    calc a*2^s
        = (a/2^(64-s)*2^(64-s)+a%2^(64-s))*2^s:=by
          rw[hd]
    _=(a%2^(64-s))*2^s+B*(a/2^(64-s)):=by
          have h4:a/2^(64-s)*2^(64-s)*2^s = B*(a/2^(64-s)):=by
            calc a/2^(64-s)*2^(64-s)*2^s
                = (a/2^(64-s))*(2^(64-s)*2^s):=by ring
            _=B*(a/2^(64-s)):=by rw[hpow]; ring
          have h5:(a/2^(64-s)*2^(64-s) + a%2^(64-s))*2^s = a/2^(64-s)*2^(64-s)*2^s + (a%2^(64-s))*2^s:=by ring
          omega
  rw[heq,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]
theorem a48 {a b s:Nat} (hs:s < 64) (hb:b < B) :
    ((a <<< s)%B) ||| (b >>> (64-s))
      = (a*2^s)%B+b/2^(64-s):=by
  have h1:(a <<< s)%B=(a%2^(64-s)) <<< s:=by
    rw[Nat.shiftLeft_eq,a33' hs,Nat.shiftLeft_eq]
  have h2:b >>> (64-s)=b/2^(64-s):=Nat.shiftRight_eq_div_pow b _
  have h3:b/2^(64-s) < 2^s:=by
    apply Nat.div_lt_of_lt_mul
    have hpow:2^(64-s)*2^s=B:=by
      rw[← pow_add]
      have e:64-s+s=64:=by omega
      rw[e]; rfl
    have e:2^s*2^(64-s)=B:=by
      rw[mul_comm]; exact hpow
    omega
  rw[h1,h2,← Nat.shiftLeft_add_eq_or_of_lt h3,Nat.shiftLeft_eq,
    ← a33' hs]
theorem a49 {a b s:Nat} (hs:0 < s) (hs64:s < 64)
    (ha:a < B) :
    (a >>> s) ||| ((b <<< (64-s))%B)
      = a/2^s+(b%2^s)*2^(64-s):=by
  have h1:(b <<< (64-s))%B=(b%2^s) <<< (64-s):=by
    rw[Nat.shiftLeft_eq]
    have h:=a33' (a:=b) (s:=64-s) (by omega)
    have e:64-(64-s)=s:=by omega
    rw[e] at h;rw[h,Nat.shiftLeft_eq]
  have h2:a >>> s=a/2^s:=Nat.shiftRight_eq_div_pow a s
  have h3:a/2^s < 2^(64-s):=by
    apply Nat.div_lt_of_lt_mul
    have hpow:2^s*2^(64-s)=B:=by
      rw[← pow_add]
      have e:s+(64-s)=64:=by omega
      rw[e]; rfl
    have e:2^(64-s)*2^s=B:=by rw[mul_comm]; exact hpow
    omega
  rw[h1,h2,Nat.or_comm,← Nat.shiftLeft_add_eq_or_of_lt h3,
    Nat.shiftLeft_eq]
  omega
theorem a50 (h l:U128) :
    new h l ⦃ y =>
      W y 0=l.val%B∧W y 1=l.val/B ∧
      W y 2=h.val%B∧W y 3=h.val/B ∧
      V y=l.val+B^2*h.val ⦄:=by
  unfold new
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  step*
  have hl:=Nat.mod_add_div l.val B
  have hh:=Nat.mod_add_div h.val B
  simp only[W,V_eq];refine⟨i_post,i1_post,i2_post,i3_post,?_⟩;change i.val+B*i1.val+B^2*i2.val+B^3*i3.val
    = l.val+B^2*h.val
  rw[i_post,i1_post,i2_post,i3_post]
  have hB2:B^2*(h.val%B+B*(h.val/B))=B^2*h.val:=by
    rw[hh]
  have e3:B^3*(h.val/B)=B^2*(B*(h.val/B)):=by ring
  have hdist:B^2*(h.val%B+B*(h.val/B))
      = B^2*(h.val%B)+B^2*(B*(h.val/B)):=by ring
  rw[hdist] at hB2;omega
def a51 (x:U256) (n:Usize):Prop :=
  n.val≤4∧V x < B^n.val ∧
  (n.val=0∨B^(n.val-1) ≤ V x) ∧
  (∀ i, n.val ≤ i → i < 4 → W x i=0) ∧
  (n.val > 0 → W x (n.val-1)≠0)
theorem a52 (x:U256)
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val≤4)
    (hzero:∀ i, iter.iter.end.val ≤ i → i < 4 → W x i=0) :
    num_words_loop iter x.items
      ⦃ n => a51 x n ⦄:=by
  unfold num_words_loop;apply loop.spec_decr_nat (fun it => it.iter.end.val)
    (fun it => it.iter.start.val=0∧it.iter.end.val≤4 ∧
      ∀ i, it.iter.end.val ≤ i → i < 4 → W x i=0)
    _ _ _ ?_ ⟨hstart,hend,hzero⟩
  rintro it ⟨hs,he,hz⟩
  unfold num_words_loop.body;apply WP.spec_bind (a30 it)
  rintro ⟨o,it1⟩ ho
  cases o with
  | none =>
    by_cases hlt:it.iter.start.val < it.iter.end.val
    · rw[if_pos hlt] at ho
      obtain⟨i,hi,-⟩:=ho
      simp at hi
    · rw[if_neg hlt] at ho
      have hend0:it.iter.end.val=0:=by omega
      refine (WP.spec_ok _).mpr ?_;unfold a51;refine⟨by decide,?_,Or.inl rfl,?_,?_⟩
      · have hV:V x=0:=a28 (fun i hi => hz i (by omega) hi);simp[hV]
      · intro i hi1 hi2;exact hz i (by omega) hi2
      · intro hgt;simp at hgt
  | some i =>
    by_cases hlt:it.iter.start.val < it.iter.end.val
    · rw[if_pos hlt] at ho
      obtain⟨i',hi',hi'end,hstart1,hend1⟩:=ho
      have hii:i=i':=by simpa using hi'
      subst hii
      have _:=@a12
      have _:=@a13
      have _:=@a14
      have _:=@a15
      have _:=@a30
      have _:=@a39
      have _:=@a40
      have _:=@a41
      have _:=@a42
      have _:=@a44
      have _:=@a50
      step*
      all_goals
        try dsimp only at *
        solve
        | (unfold a51
           have hWi:W x i.val=i1.val:=by
             simp[W,i1_post,a7,show i.val < 4 by omega]
           refine⟨by omega,?_,Or.inr ?_,?_,?_⟩
           · apply a26 (by omega);intro j hj1 hj2;apply hz <;> omega
           · apply a27 (by omega) (by omega)
             · intro j hj1 hj2;apply hz <;> omega
             · rw[show i2.val-1=i.val by omega,hWi];simp_all
           · intro j hj1 hj2;apply hz <;> omega
           · intro _;rw[show i2.val-1=i.val by omega,hWi];simp_all)
        | (have hstart1':it1.iter.start.val=0:=by
             rw[hstart1]; exact hs
           refine⟨by omega,by omega,?_,by omega⟩;intro j hj1 hj2
           by_cases hji:j=i.val
           · subst hji
             have hWi:W x i.val=i1.val:=by
               simp[W,i1_post,a7,show i.val < 4 by omega]
             rw[hWi];simp_all
           · apply hz <;> omega)
    · rw[if_neg hlt] at ho;simp at ho
theorem a53 (x:U256) :
    num_words x ⦃ n => a51 x n ⦄:=by
  unfold num_words
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  step*;apply a52
  · simp[iter_post]
  · simp[iter_post,s_post,a7]
  · intro i hi1 hi2;simp[iter_post,s_post,a7] at hi1;omega
theorem a54 (x:U256) :
    try_into_u128 x ⦃ r =>
      match r with
      | core.result.Result.Ok u => u.val=V x
      | core.result.Result.Err _ => B^2 ≤ V x ⦄:=by
  unfold try_into_u128;apply WP.spec_bind (a53 x);intro i i_post
  obtain⟨hi4,hVlt,hor,hzero,htop⟩:=i_post
  by_cases hi:2 < i.val
  · have hcond:i > 2#usize:=by
      show (2#usize).val < i.val
      simp;omega
    rw[if_pos hcond];simp only[WP.spec_ok]
    rcases hor with h|h
    · omega
    · have hpow:B^2 ≤ B^(i.val-1) :=
        Nat.pow_le_pow_right a22 (by omega)
      omega
  · have hcond:¬ i > 2#usize:=by
      show ¬ (2#usize).val < i.val
      simp;omega
    rw[if_neg hcond]
    have hw2:W x 2=0:=hzero 2 (by omega) (by norm_num)
    have hw3:W x 3=0:=hzero 3 (by omega) (by norm_num)
    have hV:V x=W x 0+B*W x 1:=by
      rw[V_eq,hw2,hw3]; ring
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    step*
    all_goals
      solve
      | omega
      | simp[a36]
      | (simp[a36] at *; omega)
      | (rw[hV]
         have hw0:W x 0 < 2^128:=by
           have h:=W_lt x 0
           norm_num [B] at h ⊢;omega
         have hw1:W x 1 < 2^128:=by
           have h:=W_lt x 1
           norm_num [B] at h ⊢;omega
         have hlt2:W x 1*2^64 < B*B:=by
           have h:=Nat.mul_lt_mul_of_lt_of_le (W_lt x 1) (le_refl B) a22
           norm_num [B] at h ⊢;omega
         have hor:=a43 (a:=W x 1) (b:=W x 0) (W_lt x 0)
         simp only[a36,i1_post,i2_post,i3_post,i4_post, i5_post,i6_post,Nat.shiftLeft_eq,Std.UScalar.val_or, UScalar.cast_val_eq];rw[← a29 x 0 (by norm_num),← a29 x 1 (by norm_num)];simp only[U128.size,show UScalarTy.U128.numBits=128 from rfl,show U128.numBits=128 by norm_num [U128.numBits]];rw[Nat.mod_eq_of_lt hw0,Nat.mod_eq_of_lt hw1]
         have hlt3:W x 1*2^64 < 2^128:=by
           norm_num [B] at hlt2 ⊢;omega
         rw[Nat.mod_eq_of_lt hlt3,hor];norm_num [B];ring)
theorem a55 (d1 d12:U128) {s2 d0 q S Vd P slow:Nat}
    (hvt:B≤2*d1.val) (hvtB:d1.val < B) (hvt2:d12.val < B)
    (hs2:s2 < B) (hP:0 < P)
    (hVlo:P*(d1.val*B+d12.val) ≤ Vd)
    (hVhi:Vd < P*(d1.val*B+d12.val+1))
    (hS:S=P*(d0*B+s2)+slow) (hslow:slow < P)
    (hqV:q*Vd ≤ S) (hSlt:S < (q+1)*Vd) (hVd:0 < Vd)
    (hqB:q < B) (hd0bound:d0 < d1.val*B+B)
    (qhat rhat cmp1 cmp2:U128)
    (hqhat:qhat.val ≤ B+1) (hrhat:rhat.val < B)
    (hd0:d0=qhat.val*d1.val+rhat.val)
    (hcmp1:cmp1.val=rhat.val*B+s2)
    (hcmp2:cmp2.val=qhat.val*d12.val)
    (hqle:q ≤ qhat.val) :
    div_loop_loop0 d1 qhat rhat d12 cmp1 cmp2
      ⦃ r => r.val < B∧q ≤ r.val∧r.val ≤ q+1 ⦄:=by
  unfold div_loop_loop0;apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1.val ≤ B+1∧st.2.1.val < B ∧
      d0=st.1.val*d1.val+st.2.1.val ∧
      st.2.2.1.val=st.2.1.val*B+s2 ∧
      st.2.2.2.val=st.1.val*d12.val∧q ≤ st.1.val)
    _ _ _ ?_ ⟨hqhat,hrhat,hd0,hcmp1,hcmp2,hqle⟩
  rintro ⟨a,b,c1,c2⟩ ⟨ha,hb,hd,hc1,hc2,hqa⟩
  dsimp only at ha hb hd hc1 hc2 hqa
  have hB2:2 ≤ B:=B_ge
  unfold div_loop_loop0.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  step*
  ·
    show 1 ≤ a.val
    have hpos:0 < i.val:=by
      by_contra hc
      push Not at hc
      have:i.val=0:=by omega
      simp_all
    rw[i_post] at hpos
    by_contra hc
    push Not at hc
    have:a.val/B=0:=Nat.div_eq_of_lt (by omega)
    omega
  ·
    have hmax:U128.max=340282366920938463463374607431768211455:=by
      norm_num [U128.max,Std.UScalar.max,U128.numBits]
    rw[hmax];norm_num [B] at hb hvtB ⊢;omega
  ·
    have hqalt:q < a.val:=by
      have hpos:0 < i.val:=by
        by_contra hc
        push Not at hc
        have hz:i.val=0:=by omega
        simp_all
      rw[i_post] at hpos
      have hge:B ≤ a.val:=by
        by_contra hc
        push Not at hc
        have hz:a.val/B=0:=Nat.div_eq_of_lt hc
        omega
      omega
    have hrhat1:B ≤ rhat1.val:=by
      by_contra hc
      push Not at hc
      have hzero:i1.val=0:=by
        rw[i1_post];exact Nat.div_eq_of_lt hc
      simp_all
    have hd0':d0=qhat1.val*d1.val+rhat1.val:=by
      have h1:qhat1.val=a.val-1:=qhat1_post
      have h2:rhat1.val=b.val+d1.val:=rhat1_post
      rw[h1,h2]
      have h3:(a.val-1)*d1.val=a.val*d1.val-d1.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d1.val ≤ a.val*d1.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine⟨?_,by omega,?_⟩
    · by_contra hc;push Not at hc
      have hmul:B*d1.val ≤ qhat1.val*d1.val := Nat.mul_le_mul_right _ hc
      have h5:d1.val ≤ B*d1.val:=Nat.le_mul_of_pos_left _ a22
      have h6:B*d1.val=d1.val*B:=by ring
      omega
    · exact a1 (B:=B) hB2 (by omega) hvtB hvt2 hs2 hP
        hVlo hVhi hS hslow hd0' hqV hSlt hVd (by omega) hrhat1
  ·
    rw[hc2]
    have h1:d12.val ≤ a.val*d12.val :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  ·
    have hqalt:q < a.val:=by
      have hpos:0 < i.val:=by
        by_contra hc
        push Not at hc
        have hz:i.val=0:=by omega
        simp_all
      rw[i_post] at hpos
      have hge:B ≤ a.val:=by
        by_contra hc
        push Not at hc
        have hz:a.val/B=0:=Nat.div_eq_of_lt hc
        omega
      omega
    have hrhat1:rhat1.val < B:=by
      by_contra hc
      push Not at hc
      have hpos:0 < i1.val:=by
        rw[i1_post];exact Nat.div_pos hc a22
      have hzero:i1.val=0:=by
        by_contra hne
        have htrue:(i1 != 0#u64)=true:=by
          simp only[bne_iff_ne,ne_eq];intro hcon;apply hne
          have hv:=congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption:¬ (i1 != 0#u64)=true) htrue
      omega
    refine⟨by omega,hrhat1,?_,?_,?_,by omega,by omega⟩
    · have h1:qhat1.val=a.val-1:=qhat1_post
      have h2:rhat1.val=b.val+d1.val:=rhat1_post
      rw[h1,h2]
      have h3:(a.val-1)*d1.val=a.val*d1.val-d1.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d1.val ≤ a.val*d1.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hc1mod:c1.val%B=s2:=by
        rw[hc1]
        have e:b.val*B+s2=s2+b.val*B:=by ring
        simp[e,Nat.add_mod,Nat.mod_eq_of_lt hs2]
      have hmod:rhat1.val%B=rhat1.val:=Nat.mod_eq_of_lt hrhat1
      rw[cmp11_post,i2_post,i3_post,hc1mod,hmod]
    · rw[cmp21_post]
      have h1:qhat1.val=a.val-1:=qhat1_post
      rw[h1]
      have h3:(a.val-1)*d12.val=a.val*d12.val-d12.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d12.val ≤ a.val*d12.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
  ·
    have hmax:U128.max=340282366920938463463374607431768211455:=by
      norm_num [U128.max,Std.UScalar.max,U128.numBits]
    rw[hmax];norm_num [B] at hb hvtB ⊢;omega
  ·
    have hqalt:q < a.val:=by
      by_cases hhi:B ≤ a.val
      · omega
      · have hc:c1.val < c2.val:=by
          have h:c2 > c1:=by assumption
          exact_mod_cast h
        exact a3 (B:=B) hB2 (by omega) hP hVlo hS hslow
          hd hqV hSlt hVd (by omega)
    have hrhat1:B ≤ rhat1.val:=by
      by_contra hc
      push Not at hc
      have hzero:i1.val=0:=by
        rw[i1_post];exact Nat.div_eq_of_lt hc
      simp_all
    have hd0':d0=qhat1.val*d1.val+rhat1.val:=by
      have h1:qhat1.val=a.val-1:=qhat1_post
      have h2:rhat1.val=b.val+d1.val:=rhat1_post
      rw[h1,h2]
      have h3:(a.val-1)*d1.val=a.val*d1.val-d1.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d1.val ≤ a.val*d1.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
    refine⟨?_,by omega,?_⟩
    · by_contra hc;push Not at hc
      have hmul:B*d1.val ≤ qhat1.val*d1.val := Nat.mul_le_mul_right _ hc
      have h5:d1.val ≤ B*d1.val:=Nat.le_mul_of_pos_left _ a22
      have h6:B*d1.val=d1.val*B:=by ring
      omega
    · exact a1 (B:=B) hB2 (by omega) hvtB hvt2 hs2 hP
        hVlo hVhi hS hslow hd0' hqV hSlt hVd (by omega) hrhat1
  ·
    rw[hc2]
    have h1:d12.val ≤ a.val*d12.val :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  ·
    have hqalt:q < a.val:=by
      by_cases hhi:B ≤ a.val
      · omega
      · have hc:c1.val < c2.val:=by
          have h:c2 > c1:=by assumption
          exact_mod_cast h
        exact a3 (B:=B) hB2 (by omega) hP hVlo hS hslow
          hd hqV hSlt hVd (by omega)
    have hrhat1:rhat1.val < B:=by
      by_contra hc
      push Not at hc
      have hpos:0 < i1.val:=by
        rw[i1_post];exact Nat.div_pos hc a22
      have hzero:i1.val=0:=by
        by_contra hne
        have htrue:(i1 != 0#u64)=true:=by
          simp only[bne_iff_ne,ne_eq];intro hcon;apply hne
          have hv:=congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption:¬ (i1 != 0#u64)=true) htrue
      omega
    refine⟨by omega,hrhat1,?_,?_,?_,by omega,by omega⟩
    · have h1:qhat1.val=a.val-1:=qhat1_post
      have h2:rhat1.val=b.val+d1.val:=rhat1_post
      rw[h1,h2]
      have h3:(a.val-1)*d1.val=a.val*d1.val-d1.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d1.val ≤ a.val*d1.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
    · have hc1mod:c1.val%B=s2:=by
        rw[hc1]
        have e:b.val*B+s2=s2+b.val*B:=by ring
        simp[e,Nat.add_mod,Nat.mod_eq_of_lt hs2]
      have hmod:rhat1.val%B=rhat1.val:=Nat.mod_eq_of_lt hrhat1
      rw[cmp11_post,i2_post,i3_post,hc1mod,hmod]
    · rw[cmp21_post]
      have h1:qhat1.val=a.val-1:=qhat1_post
      rw[h1]
      have h3:(a.val-1)*d12.val=a.val*d12.val-d12.val:=by
        rw[Nat.sub_mul,Nat.one_mul]
      have h4:d12.val ≤ a.val*d12.val := Nat.le_mul_of_pos_left _ (by omega)
      omega
  · have haB:a.val < B:=by
      have hz:i.val=0:=by
        by_contra hne
        have htrue:(i != 0#u64)=true:=by
          simp only[bne_iff_ne,ne_eq];intro hcon;apply hne
          have hv:=congrArg Std.UScalar.val hcon
          simpa using hv
        exact (by assumption:¬ (i != 0#u64)=true) htrue
      rw[i_post] at hz
      by_contra hc
      push Not at hc
      have hpos:0 < a.val/B:=Nat.div_pos hc a22
      omega
    refine⟨haB,hqa,?_⟩;exact a0 (B:=B) hB2 (by omega) hvtB hvt2 hs2 hP
      hVlo hVhi hS hslow hd hqV hSlt hVd haB (by
        have h:¬ c2 > c1:=by assumption
        have h2:¬ c1.val < c2.val:=by
          intro hc;apply h;exact_mod_cast hc
        omega)
theorem a56 (index:Usize) (dividend dv:U256)
    (qhat:U128) (hqhat:qhat.val < B) (nv:Nat)
    (hj:index.val+nv≤4)
    (iter:core.ops.range.Range Usize) (cur:U256) (k:U128)
    (ht:iter.start.val ≤ nv) (hend:iter.end.val=nv)
    (hk:k.val < B)
    (heq:(seg dividend index.val iter.start.val:Int)
      - qhat.val*seg dv 0 iter.start.val
      = seg cur index.val iter.start.val-k.val*B^iter.start.val)
    (hout:∀ i, i < index.val∨index.val+iter.start.val ≤ i →
      W cur i=W dividend i) :
    div_loop_loop1 iter index cur dv qhat k
      ⦃ r => r.2.val < B ∧ (seg dividend index.val nv:Int)-qhat.val*seg dv 0 nv = seg r.1 index.val nv-r.2.val*B^nv ∧ ∀ i, i < index.val∨index.val+nv ≤ i → W r.1 i=W dividend i ⦄:=by
  unfold div_loop_loop1;apply loop.spec_decr_nat (fun st => nv-st.1.start.val)
    (fun st => st.1.start.val ≤ nv∧st.1.end.val=nv∧st.2.2.val < B ∧
      (seg dividend index.val st.1.start.val:Int)
        - qhat.val*seg dv 0 st.1.start.val
        = seg st.2.1 index.val st.1.start.val
          - st.2.2.val*B^st.1.start.val ∧
      ∀ i, i < index.val∨index.val+st.1.start.val ≤ i → W st.2.1 i=W dividend i)
    _ _ _ ?_ ⟨ht,hend,hk,heq,hout⟩
  rintro ⟨it,cur1,kold⟩ ⟨ht1,hend1,hk1,heq1,hout1⟩
  dsimp only at ht1 hend1 hk1 heq1 hout1;unfold div_loop_loop1.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  step*
  · have hstart:it.start.val=nv:=by
      have hnot:¬ it.start.val < it.end.val:=by
        intro hlt;simp[hlt] at o_post;simp_all
      omega
    refine⟨hk1,?_,?_⟩
    · rw[← hstart]; exact heq1
    · intro j hj;apply hout1;omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i1_post];exact a46 hqhat (W_lt dv i.val)
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hle:index.val+i.val≤4:=by omega
    have hmax:4 ≤ Usize.max:=by scalar_tac
    omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i2_post]; omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i2_post]; omega
  · simp[a36]
  · simp[a36]
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hiter1:iter1.start.val=it.start.val+1:=by
      simp[hlt] at o_post;omega
    have hword:W cur1 (index.val+it.start.val)
        = W dividend (index.val+it.start.val) :=
      hout1 _ (Or.inr (le_refl _))
    have htval:t.val=((W dividend (index.val+it.start.val)
          + (B*B-kold.val))%(B*B)
        + (B*B-p.val%B))%(B*B):=by
      simp[t_post,i4_post,i3_post,i2_post,hi_eq,hword,i5_post,B]
      have hsize:U128.size=B*B:=by
        norm_num [U128.size,U128.numBits,B]
      rw[hsize];simp only[Nat.add_mod,Nat.mod_mod];norm_num [B]
    have hphi:p.val/B=i8.val:=by
      rw[i8_post]
      have hlt2:p.val/B < B:=by
        apply Nat.div_lt_of_lt_mul
        have hprod:p.val < B*B:=by
          rw[p_post,i1_post];exact a45 hqhat (W_lt dv i.val)
        omega
      simp only[UScalar.cast_val_eq,i7_post,a36,Nat.shiftRight_eq_div_pow,show UScalarTy.U64.numBits=64 from rfl];unfold B at hlt2 ⊢;rw[Nat.mod_eq_of_lt hlt2]
    have hthi:t.val/B=i10.val:=by
      rw[i10_post]
      have hlt2:t.val/B < B:=by
        apply Nat.div_lt_of_lt_mul
        have htlt:t.val < B*B:=by
          rw[htval];apply Nat.mod_lt;simp[B]
        omega
      simp only[UScalar.cast_val_eq,i9_post,a36,Nat.shiftRight_eq_div_pow,show UScalarTy.U64.numBits=64 from rfl];unfold B at hlt2 ⊢;rw[Nat.mod_eq_of_lt hlt2]
    have hknext:k1.val=(p.val/B+(B-t.val/B))%B:=by
      simp[k1_post,i11_post,← hphi,← hthi,B,U64.size,U64.numBits]
    obtain⟨hmul,hknext_lt⟩:=a6 (B:=B) (by simp[B])
      hqhat (W_lt dv it.start.val)
      (W_lt dividend (index.val+it.start.val)) hk1
      (p:=p.val) (plo:=p.val%B) (phi:=p.val/B)
      (t:=t.val) (tlo:=t.val%B) (thi:=t.val/B)
      (Knext:=k1.val)
      (by rw[p_post,i1_post,hi_eq]) rfl rfl htval rfl rfl hknext
    have hend2:iter1.end.val=nv:=by
      have h:=congrArg (fun x:Usize => x.val) o_post1
      omega
    refine⟨by omega,hend2,hknext_lt,?_,?_,by omega⟩
    · have hseg1:seg dividend1 index.val iter1.start.val
          = seg cur1 index.val it.start.val + (t.val%B)*B^it.start.val:=by
        rw[hiter1,a17]
        have hcong:seg dividend1 index.val it.start.val = seg cur1 index.val it.start.val:=by
          apply a21;intro j hj;apply dividend1_post1;omega
        rw[hcong]
        congr 1
        have h1:W dividend1 (index.val+it.start.val)=t.val%B:=by
          have h2:=dividend1_post
          rw[i2_post,hi_eq] at h2;rw[h2,i6_post]
        rw[h1]
      have hseg2:seg dividend index.val iter1.start.val = seg dividend index.val it.start.val + W dividend (index.val+it.start.val)*B^it.start.val:=by
        rw[hiter1,a17]
      have hseg3:seg dv 0 iter1.start.val = seg dv 0 it.start.val + W dv it.start.val*B^it.start.val:=by
        rw[hiter1,a17];simp
      rw[hseg1,hseg2,hseg3]
      have hp_eq:p.val=qhat.val*W dv it.start.val:=by
        rw[p_post,i1_post,hi_eq]
      have hpow:(B:Int)^iter1.start.val = (B:Int)^it.start.val*B:=by
        rw[hiter1,pow_succ]
      rw[hpow]
      have hp_eq':(p.val:Int) = qhat.val*W dv it.start.val:=by
        exact_mod_cast hp_eq
      push_cast
      push_cast at heq1 hmul
      have h2:((B:Int)^it.start.val) * ((W dividend (index.val+it.start.val):Int)
              - kold.val-p.val)
          = ((B:Int)^it.start.val) * ((t.val%B:Int)-B*k1.val):=by
        rw[hmul]
      push_cast at h2
      have h3:((B:Int)^it.start.val)*p.val = ((B:Int)^it.start.val) * (qhat.val*W dv it.start.val):=by
        rw[hp_eq']
      ring_nf at heq1 h2 h3 ⊢;linarith [heq1,h2,h3]
    · intro j hj
      have h1:W dividend1 j=W cur1 j:=by
        apply dividend1_post1;omega
      rw[h1];apply hout1;omega
theorem a57 (index:Usize) (dividend dv:U256) (nv:Nat)
    (hj:index.val+nv≤4)
    (iter:core.ops.range.Range Usize) (cur:U256)
    (k tval:U128)
    (ht:iter.start.val ≤ nv) (hend:iter.end.val=nv)
    (hk:k.val≤1)
    (heq:seg cur index.val iter.start.val+k.val*B^iter.start.val
      = seg dividend index.val iter.start.val+seg dv 0 iter.start.val)
    (hout:∀ i, i < index.val∨index.val+iter.start.val ≤ i →
      W cur i=W dividend i) :
    div_loop_loop2 iter index cur dv k tval
      ⦃ r => r.2.val≤1 ∧ seg r.1 index.val nv+r.2.val*B^nv = seg dividend index.val nv+seg dv 0 nv ∧ ∀ i, i < index.val∨index.val+nv ≤ i → W r.1 i=W dividend i ⦄:=by
  unfold div_loop_loop2;apply loop.spec_decr_nat (fun st => nv-st.1.start.val)
    (fun st => st.1.start.val ≤ nv∧st.1.end.val=nv∧st.2.2.1.val≤1 ∧
      seg st.2.1 index.val st.1.start.val + st.2.2.1.val*B^st.1.start.val = seg dividend index.val st.1.start.val + seg dv 0 st.1.start.val ∧
      ∀ i, i < index.val∨index.val+st.1.start.val ≤ i → W st.2.1 i=W dividend i)
    _ _ _ ?_ ⟨ht,hend,hk,heq,hout⟩
  rintro ⟨it,cur1,kold,tv1⟩ ⟨ht1,hend1,hk1,heq1,hout1⟩
  dsimp only at ht1 hend1 hk1 heq1 hout1;unfold div_loop_loop2.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  step*
  · have hstart:it.start.val=nv:=by
      have hnot:¬ it.start.val < it.end.val:=by
        intro hlt;simp[hlt] at o_post;simp_all
      omega
    refine⟨hk1,?_,?_⟩
    · rw[← hstart]; exact heq1
    · intro j hj;apply hout1;omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hle:index.val+i.val≤4:=by omega
    have hmax:4 ≤ Usize.max:=by scalar_tac
    omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i1_post]; omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i1_post]; omega
  · simp[a36]
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hiter1:iter1.start.val=it.start.val+1:=by
      simp[hlt] at o_post;omega
    have hword:W cur1 (index.val+it.start.val)
        = W dividend (index.val+it.start.val) :=
      hout1 _ (Or.inr (le_refl _))
    have htval:t1.val=(W dividend (index.val+it.start.val)
        + W dv it.start.val+kold.val)%(B*B):=by
      simp[t1_post,i4_post,i2_post,i3_post,i1_post,hi_eq,hword,B, U128.size,U128.numBits,Nat.add_mod]
    obtain⟨hadd,hknext_le,-⟩:=a5 (B:=B) (by simp[B])
      (W_lt dividend (index.val+it.start.val))
      (W_lt dv it.start.val) hk1
      (t:=t1.val) (tlo:=t1.val%B) (Knext:=k1.val)
      htval rfl (by
        rw[k1_post,a36,Nat.shiftRight_eq_div_pow]
        rfl)
    have hend2:iter1.end.val=nv:=by
      have h:=congrArg (fun x:Usize => x.val) o_post1
      omega
    refine⟨by omega,hend2,hknext_le,?_,?_,by omega⟩
    · have hseg1:seg dividend1 index.val iter1.start.val
          = seg cur1 index.val it.start.val + (t1.val%B)*B^it.start.val:=by
        rw[hiter1,a17]
        have hcong:seg dividend1 index.val it.start.val = seg cur1 index.val it.start.val:=by
          apply a21;intro j hj;apply dividend1_post1;omega
        rw[hcong]
        congr 1
        have h1:W dividend1 (index.val+it.start.val)=t1.val%B:=by
          have h2:=dividend1_post
          rw[i1_post,hi_eq] at h2;rw[h2,i5_post]
        rw[h1]
      have hseg2:seg dividend index.val iter1.start.val = seg dividend index.val it.start.val + W dividend (index.val+it.start.val)*B^it.start.val:=by
        rw[hiter1,a17]
      have hseg3:seg dv 0 iter1.start.val = seg dv 0 it.start.val + W dv it.start.val*B^it.start.val:=by
        rw[hiter1,a17];simp
      rw[hseg1,hseg2,hseg3]
      have hpow:B^iter1.start.val=B^it.start.val*B:=by
        rw[hiter1,pow_succ]
      rw[hpow]
      have h2:(B^it.start.val)*(t1.val%B+B*k1.val) = (B^it.start.val) * (W dividend (index.val+it.start.val) + W dv it.start.val+kold.val):=by
        rw[hadd]
      ring_nf at heq1 h2 ⊢;linarith [heq1,h2]
    · intro j hj
      have h1:W dividend1 j=W cur1 j:=by
        apply dividend1_post1;omega
      rw[h1];apply hout1;omega
theorem a58 (s:Std.U32) (x:U256) (hs:s.val < 64) :
    shift_left_loop0 s x
      ⦃ r => r.1=s∧r.2=x ⦄:=by
  unfold shift_left_loop0;apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1=s∧st.2=x) _ _ _ ?_ ⟨rfl,rfl⟩
  rintro ⟨s1,x1⟩ ⟨rfl,rfl⟩
  unfold shift_left_loop0.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  have _:=@a57
  step*
  all_goals
    solve
    | (simp[a36] at *; omega)
    | simp_all [a36]
theorem a59 (s:Std.U32) (x:U256) (hs:s.val < 64) :
    shift_right_loop0 s x
      ⦃ r => r.1=s∧r.2=x ⦄:=by
  unfold shift_right_loop0;apply loop.spec_decr_nat (fun st => st.1.val)
    (fun st => st.1=s∧st.2=x) _ _ _ ?_ ⟨rfl,rfl⟩
  rintro ⟨s1,x1⟩ ⟨rfl,rfl⟩
  unfold shift_right_loop0.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  have _:=@a57
  step*
  all_goals
    solve
    | (simp[a36] at *; omega)
    | simp_all [a36]
theorem a60 (x:U256) (s:Std.U32)
    (hs0:0 < s.val) (hs:s.val < 64)
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (cur:U256)
    (hstart:iter.iter.start.val=1) (hend:iter.iter.end.val≤4)
    (hend1:1 ≤ iter.iter.end.val)
    (hhi:∀ i, iter.iter.end.val ≤ i → i < 4 → W cur i =
      (W x i*2^s.val)%B+W x (i-1)/2^(64-s.val))
    (hlo:∀ i, i < iter.iter.end.val → W cur i=W x i) :
    shift_left_loop1 iter s cur
      ⦃ y => ∀ i, 1 ≤ i → i < 4 → W y i = (W x i*2^s.val)%B+W x (i-1)/2^(64-s.val) ∧ W y 0=W x 0 ⦄:=by
  unfold shift_left_loop1;apply loop.spec_decr_nat (fun st => st.1.iter.end.val)
    (fun st => st.1.iter.start.val=1∧st.1.iter.end.val≤4 ∧
      1 ≤ st.1.iter.end.val ∧
      (∀ i, st.1.iter.end.val ≤ i → i < 4 → W st.2 i = (W x i*2^s.val)%B+W x (i-1)/2^(64-s.val)) ∧
      ∀ i, i < st.1.iter.end.val → W st.2 i=W x i)
    _ _ _ ?_ ⟨hstart,hend,hend1,hhi,hlo⟩
  rintro ⟨it,cur1⟩ ⟨hs1,he1,he11,hhi1,hlo1⟩
  dsimp only at hs1 he1 he11 hhi1 hlo1;unfold shift_left_loop1.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  have _:=@a57
  have _:=@a59
  step*
  · simp[a36];omega
  · rw[i5_post,a36];omega
  · have hlt:it.iter.start.val < it.iter.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    obtain⟨i',hi',hi'end,hstart1,hend1'⟩:=by
      simpa [hlt] using o_post
    have hii:i=i':=by simp_all
    subst hii
    have hi1:W cur1 i.val=W x i.val:=hlo1 i.val (by omega)
    have hi4:W cur1 (i.val-1)=W x (i.val-1) :=
      hlo1 (i.val-1) (by omega)
    have h1:i1.val=W x i.val:=by
      rw[i1_post,← a29 cur1 i.val (by omega),hi1]
    have h4:i4.val=W x (i.val-1):=by
      have e:i3.val=i.val-1:=i3_post
      rw[i4_post,← a29 cur1 i3.val (by omega),e,hi4]
    have hi7:i7.val=(W x i.val*2^s.val)%B
        + W x (i.val-1)/2^(64-s.val):=by
      rw[i7_post,Std.UScalar.val_or,i2_post,i6_post,h1,h4, i5_post,a36]
      have hsize:U64.size=B:=by
        norm_num [U64.size,U64.numBits,B]
      rw[hsize];exact a48 hs (W_lt x (i.val-1))
    have hWnew:∀ j, W { items:=a } j
        = if j=i.val then i7.val else W cur1 j:=by
      intro j
      by_cases hj:j=i.val
      · simp[hj,W,a_post,a7,show i.val < 4 by omega]
      · simp[hj,W,a_post]
    have hend2:iter1.iter.end.val+1=it.iter.end.val:=hend1'
    have hstart2:iter1.iter.start.val=1:=by
      have h:=congrArg (fun x:Usize => x.val) hstart1
      omega
    refine⟨hstart2,by omega,by omega,?_,?_,by omega⟩
    · intro j hj1 hj2;rw[hWnew j]
      by_cases hj:j=i.val
      · simp[hj,hi7]
      · simp[hj];apply hhi1 <;> omega
    · intro j hj;rw[hWnew j]
      have hjne:j ≠ i.val:=by omega
      simp[hjne];exact hlo1 j (by omega)
theorem a61 (x:U256) (s:Std.U32)
    (hs0:0 < s.val) (hs:s.val < 64)
    (iter:core.ops.range.Range Usize) (cur:U256)
    (hstart:iter.start.val≤3) (hend:iter.end.val=3)
    (hlo:∀ i, i < iter.start.val → W cur i =
      W x i/2^s.val+(W x (i+1)%2^s.val)*2^(64-s.val))
    (hhi:∀ i, iter.start.val ≤ i → W cur i=W x i) :
    shift_right_loop1 iter s cur
      ⦃ y => (∀ i, i < 3 → W y i = W x i/2^s.val+(W x (i+1)%2^s.val)*2^(64-s.val)) ∧ W y 3=W x 3 ⦄:=by
  unfold shift_right_loop1;apply loop.spec_decr_nat (fun st => 3-st.1.start.val)
    (fun st => st.1.start.val≤3∧st.1.end.val=3 ∧
      (∀ i, i < st.1.start.val → W st.2 i = W x i/2^s.val+(W x (i+1)%2^s.val)*2^(64-s.val)) ∧
      ∀ i, st.1.start.val ≤ i → W st.2 i=W x i)
    _ _ _ ?_ ⟨hstart,hend,hlo,hhi⟩
  rintro ⟨it,cur1⟩ ⟨hs1,he1,hlo1,hhi1⟩
  dsimp only at hs1 he1 hlo1 hhi1;unfold shift_right_loop1.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  have _:=@a57
  have _:=@a59
  have _:=@a60
  step*
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    simp[a7];omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hle:i.val+1≤4:=by omega
    have hmax:4 ≤ Usize.max:=by scalar_tac
    show i.val+1 ≤ Usize.max
    omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    rw[i3_post]; simp[a7]; omega
  · simp[a36];omega
  · rw[i5_post,a36];omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    simp[a7];omega
  ·
    have hlt:it.start.val < it.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    have hi_eq:i.val=it.start.val:=by
      have ho:o=some it.start:=by
        simp[hlt] at o_post;exact o_post.1
      simp_all [ho]
    have hiter1:iter1.start.val=it.start.val+1:=by
      simp[hlt] at o_post;omega
    have hi1:W cur1 i.val=W x i.val:=hhi1 i.val (by omega)
    have hi4:W cur1 (i.val+1)=W x (i.val+1) :=
      hhi1 (i.val+1) (by omega)
    have h1:i1.val=W x i.val:=by
      rw[i1_post,← a29 cur1 i.val (by omega),hi1]
    have h4:i4.val=W x (i.val+1):=by
      have e:i3.val=i.val+1:=i3_post
      rw[i4_post,← a29 cur1 i3.val (by omega),e,hi4]
    have hi7:i7.val=W x i.val/2^s.val
        + (W x (i.val+1)%2^s.val)*2^(64-s.val):=by
      rw[i7_post,Std.UScalar.val_or,i2_post,i6_post,h1,h4, i5_post,a36]
      have hsize:U64.size=B:=by
        norm_num [U64.size,U64.numBits,B]
      rw[hsize];exact a49 hs0 hs (W_lt x i.val)
    have hWnew:∀ j, W { items:=a } j
        = if j=i.val then i7.val else W cur1 j:=by
      intro j
      by_cases hj:j=i.val
      · simp[hj,W,a_post,a7,show i.val < 4 by omega]
      · simp[hj,W,a_post]
    have hend2:iter1.end.val=3:=by
      have h:=congrArg (fun x:Usize => x.val) o_post1
      omega
    refine⟨by omega,hend2,?_,?_,by omega⟩
    · intro j hj;rw[hWnew j]
      by_cases hji:j=i.val
      · simp[hji,hi7]
      · simp[hji];exact hlo1 j (by omega)
    · intro j hj;rw[hWnew j]
      have hjne:j ≠ i.val:=by omega
      simp[hjne];exact hhi1 j (by omega)
theorem a62 (x:U256) (s:Std.U32) (hs:s.val < 64) :
    shift_left x s ⦃ y =>
      V y=(V x*2^s.val)%B^4 ∧
      (s.val=0 → y=x) ∧
      (∀ i, i < 4 → W y i = (W x i*2^s.val)%B+(if i=0∨s.val=0 then 0
          else W x (i-1)/2^(64-s.val))) ⦄:=by
  unfold shift_left
  have a42:(lift (Std.UScalar.cast Std.UScalarTy.U32
        NUM_WORDS)) ⦃ i => i.val=4 ⦄:=by
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*;simp[i_post,a37]
  apply WP.spec_bind a42;intro i hi
  have hi1_spec:(U64_RESOLUTION*i)
      ⦃ i1 => i1.val=256 ⦄:=by
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*
    all_goals solve|simp[a36,hi]|(rw[a36,hi]; norm_num [Std.U32.max,Std.U32.numBits])|rw[i1_post,a36,hi]
  apply WP.spec_bind hi1_spec;intro i1 hi1
  have hcond:¬ s ≥ i1:=by
    show ¬ i1.val ≤ s.val
    omega
  rw[if_neg hcond];apply WP.spec_bind (a12 x);intro result hresult;rw[hresult];apply WP.spec_bind (a58 s x hs);intro st hst
  obtain⟨hs1,hx1⟩:=hst
  obtain⟨s1,result1⟩:=st
  simp only[] at hs1 hx1;rw[hs1,hx1]
  by_cases hs0:s.val=0
  · have hcond2:s=0#u32:=by
      apply Std.UScalar.eq_of_val_eq;simp[hs0]
    show (if s=0#u32 then ok x else _) ⦃ y =>
      V y=(V x*2^s.val)%B^4 ∧
      (s.val=0 → y=x) ∧
      (∀ i, i < 4 → W y i = (W x i*2^s.val)%B+(if i=0∨s.val=0 then 0
          else W x (i-1)/2^(64-s.val))) ⦄
    simp only[hcond2,↓reduceIte];refine (WP.spec_ok _).mpr ⟨?_,fun _ => rfl,?_⟩
    · simp[hs0,Nat.mod_eq_of_lt (V_lt x)]
    · intro i hi;simp[hs0,Nat.mod_eq_of_lt (W_lt x i)]
  · have hcond2:s≠0#u32:=by
      intro hc;apply hs0
      have h2:=congrArg Std.UScalar.val hc
      simpa using h2
    show (if s=0#u32 then ok x else _) ⦃ y =>
      V y=(V x*2^s.val)%B^4 ∧
      (s.val=0 → y=x) ∧
      (∀ i, i < 4 → W y i = (W x i*2^s.val)%B+(if i=0∨s.val=0 then 0
          else W x (i-1)/2^(64-s.val))) ⦄
    simp only[hcond2,↓reduceIte]
    have hiter_spec:(core.iter.traits.iterator.Iterator.rev.trait_default
          (core.iter.traits.iterator.IteratorRange core.iter.range.StepUsize)
          (core.ops.range.Range.Insts.DoubleEndedIterator
            core.iter.range.StepUsize)
          ⟨1#usize,NUM_WORDS⟩)
        ⦃ iter => iter.iter.start.val=1∧iter.iter.end.val=4 ⦄:=by
      have _:=@a12
      have _:=@a13
      have _:=@a14
      have _:=@a15
      have _:=@a30
      have _:=@a39
      have _:=@a40
      have _:=@a41
      have _:=@a42
      have _:=@a44
      have _:=@a50
      have _:=@a53
      have _:=@a54
      have _:=@a56
      have _:=@a57
      have _:=@a59
      have _:=@a60
      have _:=@a61
      step*;simp_all [a37]
    apply WP.spec_bind hiter_spec;intro iter hiter;apply WP.spec_bind (a60 x s (by omega) hs iter x
      hiter.1 (by omega) (by omega)
      (fun i hi1 hi2 => by omega) (fun i hi => rfl))
    intro result2 result2_post
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*
    have hw:∀ i, i < 4 → W { items:=a } i =
        (W x i*2^s.val)%B+(if i=0∨s.val=0 then 0
          else W x (i-1)/2^(64-s.val)):=by
      intro i hi
      by_cases hi0:i=0
      · subst hi0
        have h1:W { items:=a } 0=i3.val:=by
          simp[W,a_post,a7]
        rw[h1,i3_post]
        have h2:i2.val=W x 0:=by
          rw[i2_post,← a29 result2 0 (by omega), (result2_post 1 (by omega) (by omega)).2]
        rw[h2];simp[hs0,Nat.shiftLeft_eq,B,U64.size,U64.numBits]
      · have h1:W { items:=a } i=W result2 i:=by
          simp[W,a_post,hi0]
        rw[h1,(result2_post i (by omega) hi).1];simp[hi0,hs0]
    exact⟨a34 hs hw,by omega,hw⟩
theorem a63 (x:U256) (s:Std.U32) (hs:s.val < 64) :
    shift_right x s ⦃ y =>
      V y=V x/2^s.val ∧
      (s.val=0 → y=x) ⦄:=by
  unfold shift_right
  have a42:(lift (Std.UScalar.cast Std.UScalarTy.U32
        NUM_WORDS)) ⦃ i => i.val=4 ⦄:=by
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*;simp[i_post,a37]
  apply WP.spec_bind a42;intro i hi
  have hi1_spec:(U64_RESOLUTION*i)
      ⦃ i1 => i1.val=256 ⦄:=by
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*
    all_goals solve|simp[a36,hi]|(rw[a36,hi]; norm_num [Std.U32.max,Std.U32.numBits])|rw[i1_post,a36,hi]
  apply WP.spec_bind hi1_spec;intro i1 hi1
  have hcond:¬ s ≥ i1:=by
    show ¬ i1.val ≤ s.val
    omega
  rw[if_neg hcond];apply WP.spec_bind (a12 x);intro result hresult;rw[hresult];apply WP.spec_bind (a59 s x hs);intro st hst
  obtain⟨hs1,hx1⟩:=hst
  obtain⟨s1,result1⟩:=st
  simp only[] at hs1 hx1;rw[hs1,hx1]
  by_cases hs0:s.val=0
  · have hcond2:s=0#u32:=by
      apply Std.UScalar.eq_of_val_eq;simp[hs0]
    show (if s=0#u32 then ok x else _) ⦃ y =>
      V y=V x/2^s.val∧(s.val=0 → y=x) ⦄
    simp only[hcond2,↓reduceIte];refine (WP.spec_ok _).mpr ⟨by simp[hs0],fun _ => rfl⟩
  · have hcond2:s≠0#u32:=by
      intro hc;apply hs0
      have h2:=congrArg Std.UScalar.val hc
      simpa using h2
    show (if s=0#u32 then ok x else _) ⦃ y =>
      V y=V x/2^s.val∧(s.val=0 → y=x) ⦄
    simp only[hcond2,↓reduceIte]
    have hi2_spec:(NUM_WORDS-1#usize)
        ⦃ i2 => i2.val=3 ⦄:=by
      have _:=@a12
      have _:=@a13
      have _:=@a14
      have _:=@a15
      have _:=@a30
      have _:=@a39
      have _:=@a40
      have _:=@a41
      have _:=@a42
      have _:=@a44
      have _:=@a50
      have _:=@a53
      have _:=@a54
      have _:=@a56
      have _:=@a57
      have _:=@a59
      have _:=@a60
      have _:=@a61
      step*
      · show 1 ≤ NUM_WORDS.val;simp[a37]
      · simp[i2_post,a37]
    apply WP.spec_bind hi2_spec;intro i2 hi2;apply WP.spec_bind (a61 x s (by omega) hs
      ⟨0#usize,i2⟩ x
      (by simp) (by simp[hi2]) (fun i hi => by simp at hi)
      (fun i hi => rfl))
    intro result2 result2_post
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    step*;refine⟨?_,by omega⟩;apply a35 (by omega) hs
    · intro i hi
      have h1:W { items:=a } i=W result2 i:=by
        simp[W,a_post,show i≠3 by omega]
      rw[h1];exact result2_post.1 i hi
    · have h1:W { items:=a } 3=i4.val:=by
        simp[W,a_post,a7]
      rw[h1,i4_post]
      have h2:i3.val=W x 3:=by
        rw[i3_post,← a29 result2 3 (by omega),result2_post.2]
      rw[h2];simp[Nat.shiftRight_eq_div_pow]
theorem a64 (dv dividend:U256) (nd:Nat)
    (hnd:nd≤4) (hd0:0 < W dv 0)
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (quotient:U256) (k:U128)
    (hstart:iter.iter.start.val=0) (hend:iter.iter.end.val ≤ nd)
    (hk:k.val < W dv 0)
    (heq:seg dividend iter.iter.end.val (nd-iter.iter.end.val)
      = seg quotient iter.iter.end.val (nd-iter.iter.end.val)*W dv 0 + k.val)
    (hqlo:∀ i, i < iter.iter.end.val → W quotient i=0)
    (hqhi:∀ i, nd ≤ i → i < 4 → W quotient i=0) :
    div_loop0 iter dv dividend quotient k
      ⦃ r => seg dividend 0 nd=seg r.1 0 nd*W dv 0+r.2.val ∧ r.2.val < W dv 0 ∧ (∀ i, nd ≤ i → i < 4 → W r.1 i=0) ⦄:=by
  unfold div_loop0;apply loop.spec_decr_nat (fun st => st.1.iter.end.val)
    (fun st => st.1.iter.start.val=0∧st.1.iter.end.val ≤ nd ∧
      st.2.2.val < W dv 0 ∧
      seg dividend st.1.iter.end.val (nd-st.1.iter.end.val) = seg st.2.1 st.1.iter.end.val (nd-st.1.iter.end.val) * W dv 0+st.2.2.val ∧
      (∀ i, i < st.1.iter.end.val → W st.2.1 i=0) ∧
      ∀ i, nd ≤ i → i < 4 → W st.2.1 i=0)
    _ _ _ ?_ ⟨hstart,hend,hk,heq,hqlo,hqhi⟩
  rintro ⟨it,q1,kold⟩ ⟨hs1,he1,hk1,heq1,hqlo1,hqhi1⟩
  dsimp only at hs1 he1 hk1 heq1 hqlo1 hqhi1;unfold div_loop0.body
  have _:=@a12
  have _:=@a13
  have _:=@a14
  have _:=@a15
  have _:=@a30
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  have _:=@a53
  have _:=@a54
  have _:=@a56
  have _:=@a57
  have _:=@a59
  have _:=@a60
  have _:=@a61
  step*
  · have hend0:it.iter.end.val=0:=by
      by_contra hc
      have hlt:it.iter.start.val < it.iter.end.val:=by omega
      simp[hlt] at o_post
      obtain⟨j',hj',-⟩:=o_post
      simp_all
    refine⟨?_,hk1,hqhi1⟩;rw[hend0] at heq1;simpa using heq1
  ·
    have hlt:it.iter.start.val < it.iter.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    obtain⟨j',hj',hj'end,hstart1,hend1'⟩:=by
      simpa [hlt] using o_post
    have hjj:j=j':=by simp_all
    subst hjj
    have hd1:d1.val=kold.val*B+W dividend j.val:=by
      rw[d1_post,i_post, Nat.mod_eq_of_lt (by have h1:=W_lt dv 0; omega),i1_post]
    have hq_lt:q.val < B:=by
      rw[q_post,d2_post,hd1];apply Nat.div_lt_of_lt_mul
      have h1:=W_lt dividend j.val
      have e:B*W dv 0=W dv 0*B:=by ring
      have h2:kold.val*B≤(W dv 0-1)*B := Nat.mul_le_mul_right B (by omega)
      have h3:(W dv 0-1)*B=W dv 0*B-B:=by
        rw[Nat.sub_mul,one_mul]
      have h4:B ≤ W dv 0*B := Nat.le_mul_of_pos_left B hd0
      omega
    rw[d2_post];exact a46 (W_lt dv 0) hq_lt
  ·
    have hlt:it.iter.start.val < it.iter.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    obtain⟨j',hj',hj'end,hstart1,hend1'⟩:=by
      simpa [hlt] using o_post
    have hjj:j=j':=by simp_all
    subst hjj
    have hd1:d1.val=kold.val*B+W dividend j.val:=by
      rw[d1_post,i_post, Nat.mod_eq_of_lt (by have h1:=W_lt dv 0; omega),i1_post]
    have hq_lt:q.val < B:=by
      rw[q_post,d2_post,hd1];apply Nat.div_lt_of_lt_mul
      have h1:=W_lt dividend j.val
      have e:B*W dv 0=W dv 0*B:=by ring
      have h2:kold.val*B≤(W dv 0-1)*B := Nat.mul_le_mul_right B (by omega)
      have h3:(W dv 0-1)*B=W dv 0*B-B:=by
        rw[Nat.sub_mul,one_mul]
      have h4:B ≤ W dv 0*B := Nat.le_mul_of_pos_left B hd0
      omega
    rw[i2_post,d2_post,q_post,d2_post,Nat.mul_comm];exact Nat.div_mul_le_self _ _
  ·
    have hlt:it.iter.start.val < it.iter.end.val:=by
      by_contra hc
      simp[hc] at o_post;simp_all
    obtain⟨j',hj',hj'end,hstart1,hend1'⟩:=by
      simpa [hlt] using o_post
    have hjj:j=j':=by simp_all
    subst hjj
    have hd1:d1.val=kold.val*B+W dividend j.val:=by
      rw[d1_post,i_post, Nat.mod_eq_of_lt (by have h1:=W_lt dv 0; omega),i1_post]
    have hq_lt:q.val < B:=by
      rw[q_post,d2_post,hd1];apply Nat.div_lt_of_lt_mul
      have h1:=W_lt dividend j.val
      have e:B*W dv 0=W dv 0*B:=by ring
      have h2:kold.val*B≤(W dv 0-1)*B := Nat.mul_le_mul_right B (by omega)
      have h3:(W dv 0-1)*B=W dv 0*B-B:=by
        rw[Nat.sub_mul,one_mul]
      have h4:B ≤ W dv 0*B := Nat.le_mul_of_pos_left B hd0
      omega
    have hknext:k1.val=d1.val-W dv 0*q.val:=by
      rw[k1_post,i2_post,d2_post]
    have hstart2:iter1.iter.start.val=0:=by
      have h:=congrArg (fun x:Usize => x.val) hstart1
      omega
    have hend2:iter1.iter.end.val=j.val:=by omega
    refine⟨hstart2,by omega,?_,?_,?_,?_,by omega⟩
    · rw[hknext,q_post,d2_post]
      have hmod:=Nat.mod_lt d1.val hd0
      have hdiv:=Nat.div_add_mod d1.val (W dv 0)
      have hle:W dv 0*(d1.val/W dv 0) ≤ d1.val := Nat.mul_div_le _ _
      omega
    · have hsegD:seg dividend j.val (nd-j.val)
          = W dividend j.val + B*seg dividend (j.val+1) (nd-(j.val+1)):=by
        have e:nd-j.val=(nd-(j.val+1))+1:=by omega
        conv_lhs => rw[e]
        exact a23 dividend j.val (nd-(j.val+1))
      have hsegQ:seg quotient1 j.val (nd-j.val) = q.val+B*seg q1 (j.val+1) (nd-(j.val+1)):=by
        have e:nd-j.val=(nd-(j.val+1))+1:=by omega
        conv_lhs => rw[e]
        rw[a23]
        have hcong:seg quotient1 (j.val+1) (nd-(j.val+1)) = seg q1 (j.val+1) (nd-(j.val+1)):=by
          apply a21;intro t ht;apply quotient1_post1;omega
        rw[hcong]
        congr 1
        rw[quotient1_post,i3_post,Nat.mod_eq_of_lt hq_lt]
      rw[hend2,hsegD,hsegQ,hknext,hd1]
      have heq2:seg dividend (j.val+1) (nd-(j.val+1)) = seg q1 (j.val+1) (nd-(j.val+1))*W dv 0 + kold.val:=by
        have h1:=heq1
        rw[show it.iter.end.val=j.val+1 by omega] at h1;exact h1
      have hle:W dv 0*q.val ≤ kold.val*B+W dividend j.val:=by
        rw[← hd1,q_post,d2_post];exact Nat.mul_div_le _ _
      have hB:B*seg dividend (j.val+1) (nd-(j.val+1)) = B*(seg q1 (j.val+1) (nd-(j.val+1))*W dv 0 + kold.val):=by
        rw[heq2]
      have hB2:(B*seg q1 (j.val+1) (nd-(j.val+1)))*W dv 0 = B*(seg q1 (j.val+1) (nd-(j.val+1))*W dv 0):=by
        ring
      have hkB:kold.val*B=B*kold.val:=by ring
      have hExpand:(q.val+B*seg q1 (j.val+1) (nd-(j.val+1))) * W dv 0 = W dv 0*q.val + B*(seg q1 (j.val+1) (nd-(j.val+1))*W dv 0):=by
        ring
      have hB3:B*(seg q1 (j.val+1) (nd-(j.val+1))*W dv 0 + kold.val) = B*(seg q1 (j.val+1) (nd-(j.val+1))*W dv 0) + B*kold.val:=by
        ring
      omega
    · intro i hi
      have h1:W quotient1 i=W q1 i:=by
        apply quotient1_post1;omega
      rw[h1];exact hqlo1 i (by omega)
    · intro i hi1 hi2
      have h1:W quotient1 i=W q1 i:=by
        apply quotient1_post1;omega
      rw[h1];exact hqhi1 i hi1 hi2
theorem a65 {ty:Std.UScalarTy} {x y z:Std.UScalar ty}
    (h:x+y=Result.ok z):z.val=x.val+y.val:=by
  have h2:=Std.UScalar.add_equiv x y
  rw[h] at h2;simp only[Result.ok,Result.match] at h2;exact h2.2.1
theorem a66 {ty:Std.UScalarTy} {x y z:Std.UScalar ty}
    (h:x-y=Result.ok z):z.val=x.val-y.val∧y.val ≤ x.val:=by
  have h2:=Std.UScalar.sub_equiv x y
  rw[h] at h2;simp only[Result.ok,Result.match] at h2
  obtain⟨h21,h22,-⟩:=h2
  constructor <;> omega
theorem a67 {ty:Std.UScalarTy} {x y z:Std.UScalar ty}
    (h:x*y=Result.ok z):z.val=x.val*y.val:=by
  have h2:=Std.UScalar.mul_equiv x y
  have h':Std.UScalar.mul x y=Result.ok z:=h
  rw[h'] at h2;simp only[Result.ok,Result.match] at h2;exact h2.2.1
theorem a68 {ty:Std.UScalarTy} {x y z:Std.UScalar ty}
    (hy:y.val≠0) (h:x/y=Result.ok z):z.val=x.val/y.val:=by
  obtain⟨z',hz',hv⟩:=Std.UScalar.div_spec x hy
  rw[h] at hz'
  have hz'':=a11 hz'
  subst hz'';exact hv
theorem a69 {ty:Std.UScalarTy} {x y z:Std.UScalar ty}
    (hy:y.val≠0) (h:x%y=Result.ok z):z.val=x.val%y.val:=by
  have h2:=a10 (Std.UScalar.rem_spec x hy) h
  exact h2
theorem a70 {x:U64} {y:Std.U32} {z:U64}
    (hy:y.val < 64) (h:x >>> y=Result.ok z) :
    z.val=x.val/2^y.val:=by
  have hspec:(x >>> y) ⦃ r => r.val=x.val/2^y.val ⦄:=by
    have _:=@a12
    have _:=@a13
    have _:=@a14
    have _:=@a15
    have _:=@a30
    have _:=@a39
    have _:=@a40
    have _:=@a41
    have _:=@a42
    have _:=@a44
    have _:=@a50
    have _:=@a53
    have _:=@a54
    have _:=@a56
    have _:=@a57
    have _:=@a59
    have _:=@a60
    have _:=@a61
    have _:=@a64
    step*
    try simp only[Nat.shiftRight_eq_div_pow]
  have h2:=a10 hspec h
  exact h2
theorem a71 {x:U256} {i:Usize} {r:U128}
    (h:get_word_u128 x i=Result.ok r) :
    i.val < 4:=by
  by_contra hc
  push Not at hc
  unfold get_word_u128 at h
  obtain⟨a,ha,-⟩:=a9 h
  unfold Std.Array.index_usize at ha
  have hlen:x.items.val.length=4:=a7 x
  simp[hlen,hc] at ha
theorem a72 {R:U256} {c j nv:Nat} (hj:j+nv≤4)
    (habove:∀ i, j+nv < i → i < 4 → W R i=0)
    (hcarry:j+nv < 4 → c=0) :
    c*B^4+V R=seg R 0 j+B^j *
      (seg R j nv+(if j+nv=4 then c else W R (j+nv))*B^nv):=by
  by_cases hhead:j+nv=4
  · rw[if_pos hhead]
    have hV:V R=seg R 0 j+B^j*seg R j nv:=by
      rw[a20]
      have e:(4:Nat)=j+nv:=by omega
      conv_lhs => rw[e]
      rw[a19];simp only[zero_add]
    rw[hV]
    have hpow:B^4=B^j*B^nv:=by
      rw[← pow_add,hhead]
    rw[hpow];ring
  · rw[if_neg hhead]
    have hc:c=0:=hcarry (by omega)
    subst hc;simp only[zero_mul,zero_add]
    have hV:V R=seg R 0 j+B^j*seg R j (4-j):=by
      rw[a20]
      have e:(4:Nat)=j+(4-j):=by omega
      conv_lhs => rw[e]
      rw[a19];simp only[zero_add]
    rw[hV]
    congr 1
    have hseg:seg R j (4-j)
        = seg R j nv+B^nv*seg R (j+nv) (4-j-nv):=by
      have e:4-j=nv+(4-j-nv):=by omega
      conv_lhs => rw[e]
      rw[a19]
    rw[hseg]
    have hfront:seg R (j+nv) (4-j-nv)=W R (j+nv):=by
      have e:4-j-nv=(4-j-nv-1)+1:=by omega
      conv_lhs => rw[e]
      rw[a23]
      have hz:seg R (j+nv+1) (4-j-nv-1)=0:=by
        apply a24;intro t ht;apply habove <;> omega
      simp[hz]
    rw[hfront];ring
theorem a25' {D:U256} {nv:Nat} (hnv:nv≤4)
    (hzero:∀ i, nv ≤ i → i < 4 → W D i=0) :
    V D=seg D 0 nv :=
  a25 hnv hzero
theorem a74 (index nvUs:Usize) (R:U256) (c:U64)
    (D Q:U256)
    (hnv:2 ≤ nvUs.val) (hj:index.val+nvUs.val≤4)
    (hDzero:∀ i, nvUs.val ≤ i → i < 4 → W D i=0)
    (hDtop:B≤2*W D (nvUs.val-1))
    (habove:∀ i, index.val+nvUs.val < i → i < 4 → W R i=0)
    (hcarry:index.val+nvUs.val < 4 → c.val=0)
    (hSlt:seg R index.val nvUs.val +
        (if index.val+nvUs.val=4 then c.val
         else W R (index.val+nvUs.val))*B^nvUs.val < V D*B)
    (result:(U256 × U256) × U64)
    (h:div_loop index nvUs R c D Q=Result.ok result) :
    ∃ digit rem:Nat, digit < B∧rem < V D ∧
      seg R index.val nvUs.val + (if index.val+nvUs.val=4 then c.val
           else W R (index.val+nvUs.val))*B^nvUs.val
        = digit*V D+rem ∧
      W result.1.1 index.val=digit ∧
      (∀ i, i ≠ index.val → W result.1.1 i=W Q i) ∧
      (∀ i, i < index.val∨index.val+nvUs.val < i → W result.1.2 i=W R i) ∧
      (∀ i, index.val+nvUs.val ≤ i → i < 4 → W result.1.2 i=0) ∧
      result.2.val=0 ∧
      result.2.val*B^4+V result.1.2 = seg R 0 index.val+B^index.val*rem:=by
  set j:=index.val with hjdef
  set nv:=nvUs.val with hnvdef
  set top:=(if j+nv=4 then c.val else W R (j+nv)) with htopdef
  set S:=seg R j nv+top*B^nv with hSdef
  set vt:=W D (nv-1) with hvtdef
  set vt2:=W D (nv-2) with hvt2def
  set P:=B^(nv-2) with hPdef
  set slow:=seg R j (nv-2) with hslowdef
  set s2:=W R (j+nv-2) with hs2def
  have hB:2 ≤ B:=B_ge
  have htop_lt:top < B:=by
    rw[htopdef]
    by_cases hh:j+nv=4 <;> simp[hh,W_lt]
    have:=c.hBounds
    simp[B] at this ⊢;omega
  have hVDseg:V D=seg D 0 nv :=
    a25' (by omega) hDzero
  have hpow_nv:B^nv=P*B^2:=by
    rw[hPdef,← pow_add]
    congr 1
    omega
  have hpow_nv1:B^(nv-1)=P*B:=by
    have e:nv-1=(nv-2)+1:=by omega
    conv_lhs => rw[e]
    rw[pow_add,pow_one,hPdef]
  have hPpos:0 < P:=by positivity
  have hVDlo:P*(vt*B+vt2) ≤ V D:=by
    rw[hVDseg]
    have hsplit:seg D 0 nv=seg D 0 (nv-2)
        + B^(nv-2)*seg D (nv-2) 2:=by
      have e:nv=(nv-2)+2:=by omega
      conv_lhs => rw[e]
      rw[a19];simp
    rw[hsplit]
    have hseg2:seg D (nv-2) 2=vt2+B*vt:=by
      have e1:nv-2+1=nv-1:=by omega
      simp[seg,Finset.sum_range_succ,hvtdef,hvt2def,e1];ring
    rw[hseg2]
    have h1:P*(vt*B+vt2)=B^(nv-2)*(vt2+B*vt):=by
      rw[hPdef]; ring
    omega
  have hVDhi:V D < P*(vt*B+vt2+1):=by
    rw[hVDseg]
    have hsplit:seg D 0 nv=seg D 0 (nv-2)
        + B^(nv-2)*seg D (nv-2) 2:=by
      have e:nv=(nv-2)+2:=by omega
      conv_lhs => rw[e]
      rw[a19];simp
    rw[hsplit]
    have hseg2:seg D (nv-2) 2=vt2+B*vt:=by
      have e1:nv-2+1=nv-1:=by omega
      simp[seg,Finset.sum_range_succ,hvtdef,hvt2def,e1];ring
    rw[hseg2]
    have hlow:seg D 0 (nv-2) < P:=a18 D 0 (nv-2)
    have h1:P*(vt*B+vt2+1)
        = B^(nv-2)*(vt2+B*vt)+P:=by
      rw[hPdef]; ring
    omega
  have hVDpos:0 < V D:=by
    have h1:0 < P*(vt*B+vt2):=by
      apply Nat.mul_pos hPpos
      have:0 < vt:=by omega
      positivity
    omega
  have hSdecomp:S=P*((top*B+W R (j+nv-1))*B+s2)+slow:=by
    rw[hSdef]
    have hsplit:seg R j nv=slow+B^(nv-2)*seg R (j+nv-2) 2:=by
      have e:nv=(nv-2)+2:=by omega
      conv_lhs => rw[e]
      rw[a19]
      have e2:j+(nv-2)=j+nv-2:=by omega
      rw[e2,hslowdef]
    rw[hsplit,hpow_nv]
    have hseg2:seg R (j+nv-2) 2=s2+B*W R (j+nv-1):=by
      have e1:j+nv-2+1=j+nv-1:=by omega
      simp[seg,Finset.sum_range_succ,hs2def,e1];ring
    rw[hseg2,hPdef];ring
  have hslow_lt:slow < P:=a18 R j (nv-2)
  set q:=S/V D with hqdef
  have hqV:q*V D ≤ S:=Nat.div_mul_le_self S (V D)
  have hSltq:S < (q+1)*V D:=by
    have h1:=Nat.div_add_mod S (V D)
    have h2:S%V D < V D:=Nat.mod_lt _ hVDpos
    have e:(q+1)*V D=q*V D+V D:=by ring
    have e2:q*V D=V D*(S/V D):=by rw[hqdef]; ring
    omega
  have hqB:q < B:=by
    rw[hqdef];apply Nat.div_lt_of_lt_mul
    have e:B*V D=V D*B:=by ring
    omega
  have hd0bound:top*B+W R (j+nv-1) < vt*B+B:=by
    by_contra hc
    push Not at hc
    have h1:P*((vt*B+B)*B) ≤ P*((top*B+W R (j+nv-1))*B+s2):=by
      apply Nat.mul_le_mul_left
      have hle:(vt*B+B)*B≤(top*B+W R (j+nv-1))*B := Nat.mul_le_mul_right B hc
      omega
    have h2:P*(vt*B+vt2+1)*B ≤ P*((vt*B+B)*B):=by
      have hvt2lt:vt2 < B:=W_lt D _
      have hle:(vt*B+vt2+1)*B≤(vt*B+B)*B := Nat.mul_le_mul_right B (by omega)
      have h3:P*(vt*B+vt2+1)*B = P*((vt*B+vt2+1)*B):=by ring
      rw[h3];exact Nat.mul_le_mul_left P hle
    have h3:V D*B < P*(vt*B+vt2+1)*B :=
      Nat.mul_lt_mul_of_lt_of_le hVDhi (le_refl B) (by omega)
    omega
  unfold div_loop at h
  obtain⟨i,hi,hrest1⟩:=a9 h
  try dsimp only at hrest1
  have hi_val:i.val=j+nv:=by
    have:=a65 hi
    omega
  obtain⟨div_hi,hdiv_hi,hrest2⟩:=a9 hrest1
  try dsimp only at hrest2
  have hdiv_hi_val:div_hi.val=top:=by
    by_cases hh:j+nv=4
    · have hcond:i=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hi_val,hh,a37]
      rw[if_pos hcond] at hdiv_hi
      have h1:=a11 hdiv_hi
      subst h1;simp[htopdef,hh]
    · have hcond:i ≠ NUM_WORDS:=by
        intro hc;apply hh
        have:=congrArg Std.UScalar.val hc
        simp[hi_val,a37] at this;omega
      rw[if_neg hcond] at hdiv_hi
      have:=a10 (a13 R i (by omega)) hdiv_hi
      simp[htopdef,hh,hi_val,this]
  obtain⟨i1,hi1,hrest3⟩:=a9 hrest2
  try dsimp only at hrest3
  have hi1_val:i1.val=j+nv-1:=by
    have:=(a66 hi1).1
    simp at this;omega
  obtain⟨i2,hi2,hrest4⟩:=a9 hrest3
  try dsimp only at hrest4
  have hi2_val:i2.val=W R (j+nv-1):=by
    have:=a10 (a13 R i1 (by omega)) hi2
    rwa [hi1_val] at this
  obtain⟨d0,hd0,hrest5⟩:=a9 hrest4
  try dsimp only at hrest5
  have hd0_val:d0.val=top*B+W R (j+nv-1):=by
    have:=a10 (a44 div_hi i2) hd0
    rwa [hdiv_hi_val,hi2_val] at this
  obtain⟨i3,hi3,hrest6⟩:=a9 hrest5
  try dsimp only at hrest6
  have hi3_val:i3.val=nv-1:=by
    have:=(a66 hi3).1
    simp at this;omega
  obtain⟨d1,hd1,hrest7⟩:=a9 hrest6
  try dsimp only at hrest7
  have hd1_val:d1.val=vt:=by
    have:=a10 (a14 D i3 (by omega)) hd1
    rwa [hi3_val] at this
  obtain⟨qhat,hqhat,hrest8⟩:=a9 hrest7
  try dsimp only at hrest8
  have hqhat_val:qhat.val=d0.val/vt:=by
    have hvtpos:vt≠0:=by omega
    have:=a68 (by rwa [hd1_val]) hqhat
    rwa [hd1_val] at this
  obtain⟨i4,hi4,hrest9⟩:=a9 hrest8
  try dsimp only at hrest9
  have hi4_val:i4.val=vt*qhat.val:=by
    have:=a67 hi4
    rwa [hd1_val] at this
  obtain⟨rhat,hrhat,hrest10⟩:=a9 hrest9
  try dsimp only at hrest10
  have hrhat_val:rhat.val=d0.val%vt:=by
    have:=(a66 hrhat).1
    rw[hi4_val,hqhat_val] at this
    have hdm:=Nat.div_add_mod d0.val vt
    omega
  obtain⟨i5,hi5,hrest11⟩:=a9 hrest10
  try dsimp only at hrest11
  have hi5_val:i5.val=j+nv-2:=by
    have:=(a66 hi5).1
    simp at this;omega
  obtain⟨d0_2,hd0_2,hrest12⟩:=a9 hrest11
  try dsimp only at hrest12
  have hd0_2_val:d0_2.val=s2:=by
    have:=a10 (a13 R i5 (by omega)) hd0_2
    rwa [hi5_val] at this
  obtain⟨i6,hi6,hrest13⟩:=a9 hrest12
  try dsimp only at hrest13
  have hi6_val:i6.val=nv-2:=by
    have:=(a66 hi6).1
    simp at this;omega
  obtain⟨d1_2,hd1_2,hrest14⟩:=a9 hrest13
  try dsimp only at hrest14
  have hd1_2_val:d1_2.val=vt2:=by
    have:=a10 (a14 D i6 (by omega)) hd1_2
    rwa [hi6_val] at this
  obtain⟨i7,hi7,hrest15⟩:=a9 hrest14
  try dsimp only at hrest15
  have hi7_val:i7.val=rhat.val:=by
    have:=a10 (a41 rhat) hi7
    rw[hrhat_val] at this
    have hlt:d0.val%vt < B:=by
      have h1:d0.val%vt < vt:=Nat.mod_lt _ (by omega)
      have h2:vt < B:=W_lt D _
      omega
    rwa [Nat.mod_eq_of_lt hlt,← hrhat_val] at this
  obtain⟨cmp1,hcmp1,hrest16⟩:=a9 hrest15
  try dsimp only at hrest16
  have hcmp1_val:cmp1.val=rhat.val*B+s2:=by
    have:=a10 (a44 i7 d0_2) hcmp1
    rwa [hi7_val,hd0_2_val] at this
  obtain⟨cmp2,hcmp2,hrest17⟩:=a9 hrest16
  try dsimp only at hrest17
  have hcmp2_val:cmp2.val=qhat.val*vt2:=by
    simp only[Std.lift] at hcmp2
    have h1:=a11 hcmp2
    subst h1;simp[hd1_2_val,B]
    have hqle:qhat.val ≤ B+1:=by
      rw[hqhat_val,hd0_val];exact a4 hB hDtop (W_lt D _) (by omega)
    have hprod:qhat.val*vt2 < B*B:=by
      have hvt2lt:vt2 < B:=W_lt D _
      nlinarith [hqle,hvt2lt,hB]
    have hsize:U128.size=B*B:=by norm_num [B,U128.size,U128.numBits]
    rw[hsize];exact Nat.mod_eq_of_lt hprod
  obtain⟨qhat1,hqhat1,hrest18⟩:=a9 hrest17
  try dsimp only at hrest18
  have hcorr:qhat1.val < B∧q ≤ qhat1.val∧qhat1.val ≤ q+1:=by
    apply a10 _ hqhat1;apply a55 d1 d1_2 (s2:=s2)
      (d0:=top*B+W R (j+nv-1)) (q:=q) (S:=S)
      (Vd:=V D) (P:=P) (slow:=slow)
    · rwa [hd1_val]
    · rw[hd1_val]; exact W_lt D _
    · rw[hd1_2_val]; exact W_lt D _
    · exact W_lt R _
    · exact hPpos
    · rwa [hd1_val,hd1_2_val]
    · rwa [hd1_val,hd1_2_val]
    · exact hSdecomp
    · exact hslow_lt
    · exact hqV
    · exact hSltq
    · exact hVDpos
    · exact hqB
    · rwa [hd1_val]
    · rw[hqhat_val,hd0_val];exact a4 hB hDtop (W_lt D _) (by omega)
    · rw[hrhat_val]
      have h1:d0.val%vt < vt:=Nat.mod_lt _ (by omega)
      have h2:vt < B:=W_lt D _
      omega
    · rw[hqhat_val,hrhat_val,hd1_val]
      have hdm:=Nat.div_add_mod d0.val vt
      have e:vt*(d0.val/vt)=(d0.val/vt)*vt:=by ring
      omega
    · exact hcmp1_val
    · rw[hcmp2_val,hd1_2_val]
    · rw[hqhat_val,hd0_val];apply a2 hB (by omega) (W_lt D _) (W_lt R _) hPpos
        hVDlo hSdecomp hslow_lt hqV
  obtain⟨⟨dividend1,k⟩,hmulsub,hrest19⟩:=a9 hrest18
  try dsimp only at hrest19
  have hmul:k.val < B ∧
      (seg R j nv:Int)-qhat1.val*seg D 0 nv = seg dividend1 j nv-k.val*B^nv ∧
      ∀ i, i < j∨j+nv ≤ i → W dividend1 i=W R i:=by
    have hspec:=a56 index R D qhat1 hcorr.1 nv (by omega)
      ⟨0#usize,nvUs⟩ R 0#u128
      (by simp) (by rfl) (by simp[B])
      (by simp[seg]) (by intro i _; rfl)
    have:=a10 hspec hmulsub
    simpa using this
  obtain⟨d_head,hd_head,hrest20⟩:=a9 hrest19
  try dsimp only at hrest20
  have hd_head_val:d_head.val=top:=by
    by_cases hh:j+nv=4
    · have hcond:i=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hi_val,hh,a37]
      rw[if_pos hcond] at hd_head
      have h1:=a11 hd_head
      subst h1;simp[htopdef,hh,B]
    · have hcond:i ≠ NUM_WORDS:=by
        intro hc;apply hh
        have:=congrArg Std.UScalar.val hc
        simp[hi_val,a37] at this;omega
      rw[if_neg hcond] at hd_head
      obtain⟨i8,hi8,hd_headrest1⟩:=a9 hd_head
      try dsimp only at hrest20
      have hi8_val:i8.val=j+nv:=by
        have:=a65 hi8
        omega
      have:=a10 (a14 dividend1 i8 (by omega)) hd_headrest1
      rw[hi8_val,hmul.2.2 (j+nv) (Or.inr (le_refl _))] at this;simp[htopdef,hh,this]
  obtain⟨t,ht,hrest21⟩:=a9 hrest20
  try dsimp only at hrest21
  have ht_val:t.val=(top+(B*B-k.val))%(B*B):=by
    simp only[Std.lift] at ht
    have h1:=a11 ht
    subst h1;simp[hd_head_val,B,U128.size,U128.numBits]
  obtain⟨⟨dividend2,c1⟩,hdiv2,hrest22⟩:=a9 hrest21
  try dsimp only at hrest22
  have hdiv2_out:∀ i, i < j∨j+nv < i → W dividend2 i=W R i:=by
    by_cases hh:j+nv=4
    · have hcond:i=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hi_val,hh,a37]
      rw[if_pos hcond] at hdiv2
      obtain⟨c2,hc2,hdiv2rest1⟩:=a9 hdiv2
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest1
      injection h1 with h2 h3
      subst h2;intro i hi;apply hmul.2.2;omega
    · have hcond:i ≠ NUM_WORDS:=by
        intro hc;apply hh
        have:=congrArg Std.UScalar.val hc
        simp[hi_val,a37] at this;omega
      rw[if_neg hcond] at hdiv2
      obtain⟨i8,hi8,hdiv2rest2⟩:=a9 hdiv2
      try dsimp only at hrest22
      obtain⟨i9,hi9,hdiv2rest3⟩:=a9 hdiv2rest2
      try dsimp only at hrest22
      obtain⟨dividend3,hdividend3,hdiv2rest4⟩:=a9 hdiv2rest3
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest4
      injection h1 with h2 h3
      subst h2
      have hi8_val:i8.val=j+nv:=by
        have:=a65 hi8
        omega
      have hupd:=a10 (a15 dividend1 i8 (by omega) i9)
        hdividend3
      intro i hi;rw[hupd.2.1 i (by omega)];apply hmul.2.2;omega
  have hdiv2_seg:seg dividend2 j nv=seg dividend1 j nv:=by
    by_cases hh:j+nv=4
    · have hcond:i=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hi_val,hh,a37]
      rw[if_pos hcond] at hdiv2
      obtain⟨c2,hc2,hdiv2rest5⟩:=a9 hdiv2
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest5
      injection h1 with h2 h3
      subst h2
      rfl
    · have hcond:i ≠ NUM_WORDS:=by
        intro hc;apply hh
        have:=congrArg Std.UScalar.val hc
        simp[hi_val,a37] at this;omega
      rw[if_neg hcond] at hdiv2
      obtain⟨i8,hi8,hdiv2rest6⟩:=a9 hdiv2
      try dsimp only at hrest22
      obtain⟨i9,hi9,hdiv2rest7⟩:=a9 hdiv2rest6
      try dsimp only at hrest22
      obtain⟨dividend3,hdividend3,hdiv2rest8⟩:=a9 hdiv2rest7
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest8
      injection h1 with h2 h3
      subst h2
      have hi8_val:i8.val=j+nv:=by
        have:=a65 hi8
        omega
      have hupd:=a10 (a15 dividend1 i8 (by omega) i9)
        hdividend3
      apply a21;intro t ht;rw[hupd.2.1];omega
  have hc1_val:(j+nv=4 → c1.val=t.val%B)
      ∧ (j+nv < 4 → c1=c):=by
    constructor
    · intro hh
      have hcond:i=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hi_val,hh,a37]
      rw[if_pos hcond] at hdiv2
      obtain⟨c2,hc2,hdiv2rest9⟩:=a9 hdiv2
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest9
      injection h1 with h2 h3
      subst h3
      have h2:=a10 (a41 t) hc2
      exact h2
    · intro hh
      have hcond:i ≠ NUM_WORDS:=by
        intro hc
        have:=congrArg Std.UScalar.val hc
        simp[hi_val,a37] at this;omega
      rw[if_neg hcond] at hdiv2
      obtain⟨i8,hi8,hdiv2rest10⟩:=a9 hdiv2
      try dsimp only at hrest22
      obtain⟨i9,hi9,hdiv2rest11⟩:=a9 hdiv2rest10
      try dsimp only at hrest22
      obtain⟨dividend3,hdividend3,hdiv2rest12⟩:=a9 hdiv2rest11
      try dsimp only at hrest22
      have h1:=a11 hdiv2rest12
      injection h1 with h2 h3
      exact h3.symm
  have hdiv2_head:j+nv < 4 → W dividend2 (j+nv)=t.val%B:=by
    intro hh
    have hcond:i ≠ NUM_WORDS:=by
      intro hc
      have:=congrArg Std.UScalar.val hc
      simp[hi_val,a37] at this;omega
    rw[if_neg hcond] at hdiv2
    obtain⟨i8,hi8,hdiv2rest13⟩:=a9 hdiv2
    try dsimp only at hrest22
    obtain⟨i9,hi9,hdiv2rest14⟩:=a9 hdiv2rest13
    try dsimp only at hrest22
    obtain⟨dividend3,hdividend3,hdiv2rest15⟩:=a9 hdiv2rest14
    try dsimp only at hrest22
    have h1:=a11 hdiv2rest15
    injection h1 with h2 h3
    subst h2
    have hi8_val:i8.val=j+nv:=by
      have:=a65 hi8
      omega
    have hupd:=a10 (a15 dividend1 i8 (by omega) i9)
      hdividend3
    have hi9_val:i9.val=t.val%B:=by
      have h2:=a10 (a41 t) hi9
      exact h2
    rw[← hi8_val,hupd.1,hi9_val]
  have hkey:(seg dividend1 j nv:Int)+(top:Int)*B^nv
      - k.val*B^nv=S-qhat1.val*V D:=by
    have h1:=hmul.2.1
    rw[← hVDseg] at h1
    have hS:(S:Int)=seg R j nv+top*B^nv:=by
      rw[hSdef]; push_cast; ring
    push_cast
    push_cast at h1
    linarith [h1,hS]
  by_cases hborrow:k.val > top
  ·
    have hcond:k > d_head:=by
      show d_head.val < k.val
      omega
    try dsimp only at hrest22
    simp only[hcond,↓reduceIte] at hrest22
    obtain⟨qhat2,hqhat2,hrest23⟩:=a9 hrest22
    try dsimp only at hrest23
    have hqhat2_val:qhat2.val=qhat1.val-1:=(a66 hqhat2).1
    obtain⟨⟨dividend3,k1⟩,hadd,hrest24⟩:=a9 hrest23
    try dsimp only at hrest24
    have hadd_post:k1.val≤1 ∧
        seg dividend3 j nv+k1.val*B^nv = seg dividend2 j nv+seg D 0 nv ∧
        ∀ i, i < j∨j+nv ≤ i → W dividend3 i=W dividend2 i:=by
      have hspec:=a57 index dividend2 D nv (by omega)
        ⟨0#usize,nvUs⟩ dividend2 0#u128 t
        (by simp) (by rfl) (by simp) (by simp[seg])
        (by intro i _; rfl)
      have:=a10 hspec hadd
      simpa using this
    obtain⟨i8,hi8,hrest25⟩:=a9 hrest24
    try dsimp only at hrest25
    have hi8_val:i8.val=j+nv:=by
      have:=a65 hi8
      omega
    obtain⟨i9,hi9,hrest26⟩:=a9 hrest25
    try dsimp only at hrest26
    have hhead_lt:j+nv < 4:=by
      have:=a71 hi9
      omega
    have hi9_val:i9.val=W dividend3 (j+nv):=by
      have:=a10 (a14 dividend3 i8 (by omega)) hi9
      rwa [hi8_val] at this
    obtain⟨i10,hi10,hrest27⟩:=a9 hrest26
    try dsimp only at hrest27
    obtain⟨new_carry,hnew_carry,hrest28⟩:=a9 hrest27
    try dsimp only at hrest28
    obtain⟨⟨dividend4,c2⟩,hdiv4,hrest29⟩:=a9 hrest28
    try dsimp only at hrest29
    have hcond2:i ≠ NUM_WORDS:=by
      intro hc
      have:=congrArg Std.UScalar.val hc
      simp[hi_val,a37] at this;omega
    rw[if_neg hcond2] at hdiv4
    obtain⟨i11,hi11,hdiv4⟩:=a9 hdiv4
    try dsimp only at hrest29
    obtain⟨i12,hi12,hdiv4⟩:=a9 hdiv4
    try dsimp only at hrest29
    obtain⟨i13,hi13,hdiv4⟩:=a9 hdiv4
    try dsimp only at hrest29
    obtain⟨dividend5,hdividend5,hdiv4⟩:=a9 hdiv4
    try dsimp only at hrest29
    have h1:=a11 hdiv4
    injection h1 with h2 h3
    subst h2
    obtain⟨i14,hi14,hrest30⟩:=a9 hrest29
    try dsimp only at hrest30
    obtain⟨quotient1,hquotient1,hrest31⟩:=a9 hrest30
    try dsimp only at hrest31
    have hres:=a11 hrest31
    subst hres
    have hqhat1_eq:qhat1.val=q+1:=by
      by_contra hc
      have hqe:qhat1.val=q:=by omega
      have hrem:S-q*V D < V D:=by
        have h1:S < (q+1)*V D:=hSltq
        have e:(q+1)*V D=q*V D+V D:=by ring
        omega
      have hseg_lt:seg dividend1 j nv < B^nv:=a18 _ _ _
      have hVD_lt:V D < B^nv:=by
        rw[hVDseg]; exact a18 D 0 nv
      have hkey2:(seg dividend1 j nv:Int) = (S-q*V D:Nat)+(k.val-top)*B^nv:=by
        rw[hqe] at hkey
        have h1:(S:Int)-q*V D=((S-q*V D:Nat):Int):=by
          simp only[Int.ofNat_sub hqV,Nat.cast_mul]
        push_cast
        push_cast at hkey
        have hkgt:(top:Int) < k.val:=by exact_mod_cast hborrow
        have h2:((k.val-top:Nat):Int)=k.val-top:=by
          simp only[Int.ofNat_sub (by omega:top ≤ k.val)]
        linarith [hkey,h1,h2]
      have hge:B^nv ≤ seg dividend1 j nv:=by
        have hnat:seg dividend1 j nv = (S-q*V D)+(k.val-top)*B^nv:=by
          apply Int.ofNat.inj;show ((seg dividend1 j nv:Nat):Int) = ((S-q*V D+(k.val-top)*B^nv:Nat):Int)
          push_cast
          rw[Int.ofNat_sub (by omega:top ≤ k.val)]
          push_cast at hkey2
          exact hkey2
        have hkt:1 ≤ k.val-top:=by omega
        have hmul2:B^nv≤(k.val-top)*B^nv := Nat.le_mul_of_pos_left _ hkt
        omega
      omega
    have hrem_eq:S=q*V D+(S-q*V D):=by omega
    have hrem_lt:S-q*V D < V D:=by
      have e:(q+1)*V D=q*V D+V D:=by ring
      omega
    have hseg3_eq:seg dividend3 j nv+k1.val*B^nv
        = (S-q*V D)+(k.val-top)*B^nv:=by
      have h1:=hadd_post.2.1
      rw[hdiv2_seg,← hVDseg] at h1
      have hkey2:(seg dividend1 j nv:Int)+V D = (S-q*V D:Nat)+(k.val-top)*B^nv:=by
        rw[hqhat1_eq] at hkey
        have h2:(S:Int)-(q+1)*V D+V D = ((S-q*V D:Nat):Int):=by
          simp only[Int.ofNat_sub hqV,Nat.cast_mul];ring
        have h3:((k.val-top:Nat):Int)=k.val-top:=by
          simp only[Int.ofNat_sub (by omega:top ≤ k.val)]
        push_cast
        push_cast at hkey
        linarith [hkey,h2,h3]
      have h4:seg dividend1 j nv+V D = (S-q*V D)+(k.val-top)*B^nv:=by
        apply Int.ofNat.inj;show ((seg dividend1 j nv+V D:Nat):Int) = ((S-q*V D+(k.val-top)*B^nv:Nat):Int)
        push_cast
        rw[Int.ofNat_sub (by omega:top ≤ k.val)]
        push_cast at hkey2
        exact hkey2
      rw[h1];exact h4
    have hseg3_lt:seg dividend3 j nv < B^nv:=a18 _ _ _
    have hrem_lt2:S-q*V D < B^nv:=by
      have hVD_lt:V D < B^nv:=by
        rw[hVDseg]; exact a18 D 0 nv
      omega
    have hk1mul:k1.val*B^nv ≤ B^nv:=by
      calc k1.val*B^nv≤1*B^nv :=
            Nat.mul_le_mul_right _ hadd_post.1
      _=B^nv:=one_mul _
    have hkt_eq:k.val-top=1:=by
      by_contra hc
      have hkt2:2 ≤ k.val-top:=by omega
      have hmul2:2*B^nv≤(k.val-top)*B^nv := Nat.mul_le_mul_right _ hkt2
      omega
    have hkt1:k.val-top=1∧k1.val=1
        ∧ seg dividend3 j nv=S-q*V D:=by
      rw[hkt_eq] at hseg3_eq;simp at hseg3_eq
      by_cases hk1:k1.val=0
      · rw[hk1] at hseg3_eq;simp at hseg3_eq;omega
      · have hk1eq:k1.val=1:=by omega
        rw[hk1eq] at hseg3_eq;simp at hseg3_eq;exact⟨hkt_eq,hk1eq,by omega⟩
    have hhead2:W dividend2 (j+nv)=B-1:=by
      rw[hdiv2_head hhead_lt,ht_val]
      have hk_eq:k.val=top+1:=by omega
      rw[hk_eq]
      have h1:(top+(B*B-(top+1)))%(B*B)=B*B-1:=by
        have htopB:top < B:=htop_lt
        have hBB:B ≤ B*B:=by
          calc B=B*1:=by ring
          _ ≤ B*B:=Nat.mul_le_mul_left B (by omega)
        rw[Nat.mod_eq_of_lt (by omega)];omega
      rw[h1]
      have h2:(B*B-1)%B=B-1:=by
        have h3:B*B-1=(B-1)*B+(B-1):=by
          cases B with
          | zero => omega
          | succ n => simp[Nat.succ_mul,Nat.mul_succ]
        simp[h3,Nat.add_mod,Nat.mod_eq_of_lt (by omega:B-1 < B)]
      exact h2
    have hhead3:W dividend3 (j+nv)=B-1:=by
      rw[hadd_post.2.2 (j+nv) (Or.inr (le_refl _)),hhead2]
    have hupd5:=a10 (a15 dividend3 i8 (by omega) i13)
      hdividend5
    have hi13_val:i13.val=0:=by
      have hi11_val:i11.val=W dividend3 (j+nv):=by
        have:=a10 (a14 dividend3 i8 (by omega)) hi11
        rwa [hi8_val] at this
      have hi12_val:i12.val=(B-1+1)%(B*B):=by
        simp only[Std.lift] at hi12
        have h1:=a11 hi12
        subst h1;simp[hi11_val,hhead3,hkt1.2.1,B,U128.size,U128.numBits]
      have:=a10 (a41 i12) hi13
      rw[hi12_val] at this
      have hBB:B < B*B:=by
        have h1:B*1 < B*B := (Nat.mul_lt_mul_left a22).mpr (by omega)
        simpa using h1
      simp[Nat.mod_eq_of_lt hBB] at this
      have hB1:B-1+1=B:=by omega
      rw[hB1,Nat.mod_self] at this;exact this
    have hquot:=a10 (a15 Q index (by omega) i14)
      hquotient1
    have hi14_val:i14.val=q:=by
      have:=a10 (a41 qhat2) hi14
      rw[hqhat2_val,hqhat1_eq] at this;simp[Nat.mod_eq_of_lt hqB] at this;omega
    refine⟨q,S-q*V D,hqB,hrem_lt,?_,?_,?_,?_,?_,?_,?_⟩
    · exact hrem_eq
    · rw[hquot.1,hi14_val]
    · intro i hi;exact hquot.2.1 i hi
    · intro i hi;rw[hupd5.2.1 i (by omega),hadd_post.2.2 i (by omega)];exact hdiv2_out i hi
    · intro i hi1 hi2
      by_cases hie:i=j+nv
      · subst hie;rw[← hi8_val,hupd5.1,hi13_val]
      · rw[hupd5.2.1 i (by omega),hadd_post.2.2 i (by omega)];exact (hdiv2_out i (Or.inr (by omega))).trans
          (habove i (by omega) hi2)
    · rw[← h3,hc1_val.2 hhead_lt];exact hcarry hhead_lt
    · have hseg5:seg dividend5 j nv=S-q*V D:=by
        have hcong:seg dividend5 j nv=seg dividend3 j nv:=by
          apply a21;intro t ht;rw[hupd5.2.1];omega
        rw[hcong,hkt1.2.2]
      have hlow:seg dividend5 0 j=seg R 0 j:=by
        apply a21;intro t ht;simp only[zero_add];rw[hupd5.2.1 t (by omega),hadd_post.2.2 t (by omega)];exact hdiv2_out t (Or.inl (by omega))
      have hc2:c2.val=0:=by
        rw[← h3,hc1_val.2 hhead_lt];exact hcarry hhead_lt
      have hdecomp:=a72 (R:=dividend5) (c:=c2.val)
        (j:=j) (nv:=nv) hj
        (fun i hi1 hi2 => by
          by_cases hie:i=j+nv
          · subst hie;rw[← hi8_val,hupd5.1,hi13_val]
          · rw[hupd5.2.1 i (by omega),hadd_post.2.2 i (by omega)];exact (hdiv2_out i (Or.inr (by omega))).trans
              (habove i hi1 hi2))
        (fun _ => hc2)
      have hhead5:W dividend5 (j+nv)=0:=by
        rw[← hi8_val,hupd5.1,hi13_val]
      rw[hdecomp,hlow,hseg5]
      by_cases hh:j+nv=4 <;> simp[hh,hc2,hhead5]
  ·
    have hcond:¬ k > d_head:=by
      show ¬ d_head.val < k.val
      omega
    try dsimp only at hrest22
    simp only[hcond,↓reduceIte] at hrest22
    obtain⟨i8,hi8,hrest32⟩:=a9 hrest22
    try dsimp only at hrest32
    obtain⟨quotient1,hquotient1,hrest33⟩:=a9 hrest32
    try dsimp only at hrest33
    have hres:=a11 hrest33
    subst hres
    have hqhat1_eq:qhat1.val=q:=by
      by_contra hc
      have hqe:qhat1.val=q+1:=by omega
      have hseg_lt:seg dividend1 j nv < B^nv:=a18 _ _ _
      have hrem_lt:S-q*V D < V D:=by
        have e:(q+1)*V D=q*V D+V D:=by ring
        omega
      rw[hqe] at hkey
      have h1:(S:Int)-(q+1)*V D = ((S-q*V D:Nat):Int)-V D:=by
        simp only[Int.ofNat_sub hqV,Nat.cast_mul];ring
      push_cast at hkey
      have htopk:(top:Int) ≥ k.val:=by exact_mod_cast (by omega:k.val ≤ top)
      have hpos:(0:Int) < B^nv:=by positivity
      have hprod:(k.val:Int)*B^nv ≤ top*B^nv := mul_le_mul_of_nonneg_right htopk (le_of_lt hpos)
      have hseg0:(0:Int) ≤ seg dividend1 j nv:=by positivity
      have hrem0:(0:Int)≤((S-q*V D:Nat):Int):=by positivity
      have hVDposI:(0:Int) < V D:=by exact_mod_cast hVDpos
      linarith [hkey,h1,hprod,hseg0,hrem0,hVDposI]
    have hrem_eq:S=q*V D+(S-q*V D):=by omega
    have hrem_lt:S-q*V D < V D:=by
      have e:(q+1)*V D=q*V D+V D:=by ring
      omega
    have ht0:top=k.val∧seg dividend1 j nv=S-q*V D:=by
      rw[hqhat1_eq] at hkey
      have h1:(S:Int)-q*V D=((S-q*V D:Nat):Int):=by
        simp only[Int.ofNat_sub hqV,Nat.cast_mul]
      have hseg_lt:seg dividend1 j nv < B^nv:=a18 _ _ _
      have hrem_lt2:S-q*V D < B^nv:=by
        have hVD_lt:V D < B^nv:=by
          rw[hVDseg]; exact a18 D 0 nv
        omega
      have hpos:(0:Int) < B^nv:=by positivity
      have htop_eq:top=k.val:=by
        by_contra hc
        have hgt:(top:Int) ≥ k.val+1:=by
          have hlt:k.val < top:=by omega
          exact_mod_cast hlt
        have hprod:((k.val:Int)+1)*B^nv ≤ top*B^nv := mul_le_mul_of_nonneg_right hgt (le_of_lt hpos)
        have hexp:((k.val:Int)+1)*B^nv = k.val*B^nv+B^nv:=by ring
        push_cast at hkey
        have hsegI:(seg dividend1 j nv:Int) < B^nv:=by
          exact_mod_cast hseg_lt
        have hremI:((S-q*V D:Nat):Int) < B^nv:=by
          exact_mod_cast hrem_lt2
        linarith [hkey,h1,hprod,hexp,hsegI,hremI,hpos]
      refine⟨htop_eq,?_⟩
      have htop_eqI:(top:Int)=k.val:=by exact_mod_cast htop_eq
      have h2:(seg dividend1 j nv:Int)=((S-q*V D:Nat):Int):=by
        push_cast at hkey
        have hprod:(top:Int)*B^nv=k.val*B^nv:=by
          rw[htop_eqI]
        linarith [hkey,h1,hprod]
      exact_mod_cast h2
    have ht_val0:t.val=0:=by
      rw[ht_val,ht0.1]
      have hkB:k.val < B:=hmul.1
      have hBB:k.val ≤ B*B:=by
        calc k.val ≤ B:=by omega
        _=B*1:=by ring
        _ ≤ B*B:=Nat.mul_le_mul_left B (by omega)
      rw[Nat.add_sub_cancel' hBB,Nat.mod_self]
    have hquot:=a10 (a15 Q index (by omega) i8)
      hquotient1
    have hi8_val:i8.val=q:=by
      have:=a10 (a41 qhat1) hi8
      rw[hqhat1_eq,Nat.mod_eq_of_lt hqB] at this;exact this
    refine⟨q,S-q*V D,hqB,hrem_lt,hrem_eq,?_,?_,?_,?_,?_,?_⟩
    · rw[hquot.1,hi8_val]
    · intro i hi;exact hquot.2.1 i hi
    · intro i hi;exact hdiv2_out i hi
    · intro i hi1 hi2
      by_cases hh:j+nv=4
      · omega
      · by_cases hie:i=j+nv
        · subst hie;rw[hdiv2_head (by omega),ht_val0];simp
        · exact (hdiv2_out i (Or.inr (by omega))).trans (habove i (by omega) hi2)
    · by_cases hh:j+nv=4
      · rw[hc1_val.1 hh,ht_val0];simp
      · rw[hc1_val.2 (by omega)];exact hcarry (by omega)
    · have hseg2:seg dividend2 j nv=S-q*V D:=by
        rw[hdiv2_seg,ht0.2]
      have hlow:seg dividend2 0 j=seg R 0 j:=by
        apply a21;intro t ht;exact hdiv2_out (0+t) (Or.inl (by omega))
      have hc1:c1.val=0:=by
        by_cases hh:j+nv=4
        · rw[hc1_val.1 hh,ht_val0]; simp
        · rw[hc1_val.2 (by omega)]; exact hcarry (by omega)
      have hdecomp:=a72 (R:=dividend2) (c:=c1.val)
        (j:=j) (nv:=nv) hj
        (fun i hi1 hi2 => by
          rw[hdiv2_out i (Or.inr hi1)];exact habove i hi1 hi2)
        (fun _ => hc1)
      have hhead2:W dividend2 (j+nv)=0:=by
        by_cases hh:j+nv=4
        · rw[hh];simp[W,a7]
        · rw[hdiv2_head (by omega),ht_val0];simp
      rw[hdecomp,hlow,hseg2]
      by_cases hh:j+nv=4 <;> simp[hh,hc1,hhead2]
theorem a75 (D:U256) (nvUs:Usize) (U0:Nat)
    (hnv:2 ≤ nvUs.val)
    (hDzero:∀ i, nvUs.val ≤ i → i < 4 → W D i=0)
    (hDtop:B≤2*W D (nvUs.val-1))
    (hVDpos:0 < V D) :
    ∀ (m:Nat) (iter:core.iter.adapters.rev.Rev
        (core.ops.range.Range Usize)) (R Q:U256) (c:U64),
      iter.iter.start.val=0 → iter.iter.end.val=m →
      m+nvUs.val≤5 →
      U0=V Q*V D+(c.val*B^4+V R) →
      c.val*B^4+V R < V D*B^m →
      (∀ i, i < m → W Q i=0) →
      (∀ i, m+nvUs.val-1 < i → i < 4 → W R i=0) →
      (m+nvUs.val-1 < 4 → c.val=0) →
      ∀ result:U256 × U256, div_loop1 iter D R Q nvUs c = Result.ok result → U0=V result.2*V D+V result.1∧V result.1 < V D:=by
  intro m
  induction m with
  | zero =>
    intro iter R Q c hstart hend hmnv heq hlt hqlo habove hcarry result h;unfold div_loop1 at h;unfold Std.loop at h
    try dsimp only at h
    obtain⟨r,hr,hrest34⟩:=a9 h
    try dsimp only at hrest34
    unfold div_loop1.body at hr
    try dsimp only at hr
    obtain⟨⟨o,iter1⟩,ho,hrrest1⟩:=a9 hr
    try dsimp only at hrest34
    have ho_post:=a10 (a30 iter) ho
    rw[hstart,hend] at ho_post;simp at ho_post
    obtain⟨ho_none,-⟩:=ho_post
    subst ho_none
    have hr1:=a11 hrrest1
    subst hr1
    have hres:=a11 hrest34
    subst hres
    have hnv4:nvUs.val≤4:=by
      by_contra hc
      push Not at hc
      have h1:W D (nvUs.val-1)=0:=by
        unfold W;simp[List.getElem!_eq_getElem?_getD,a7, show ¬ nvUs.val-1 < 4 by omega]
      have hB:=a22
      omega
    have hc0:c.val=0:=hcarry (by omega)
    simp only[pow_zero,mul_one] at heq hlt;constructor
    · simp[hc0] at heq;omega
    · simp[hc0] at hlt;omega
  | succ m ih =>
    intro iter R Q c hstart hend hmnv heq hlt hqlo habove hcarry result h;unfold div_loop1 at h;unfold Std.loop at h
    try dsimp only at h
    obtain⟨r,hr,hrest35⟩:=a9 h
    try dsimp only at hrest35
    unfold div_loop1.body at hr
    try dsimp only at hr
    obtain⟨⟨o,iter1⟩,ho,hrrest2⟩:=a9 hr
    try dsimp only at hrest35
    have ho_post:=a10 (a30 iter) ho
    rw[hstart,hend] at ho_post;simp at ho_post
    obtain⟨jUs,ho_some,hjUs,hiter1_start,hiter1_end⟩:=ho_post
    subst ho_some
    obtain⟨⟨⟨Q1,R1⟩,c1⟩,hdiv,hrrest3⟩:=a9 hrrest2
    try dsimp only at hrest35
    have hr1:=a11 hrrest3
    subst hr1
    have hj_eq:jUs.val=m:=by omega
    have hSlt:seg R jUs.val nvUs.val +
        (if jUs.val+nvUs.val=4 then c.val
         else W R (jUs.val+nvUs.val))*B^nvUs.val < V D*B:=by
      have hdecomp:=a72 (R:=R) (c:=c.val)
        (j:=jUs.val) (nv:=nvUs.val) (by omega)
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega))
      by_contra hc
      push Not at hc
      have hmul:B^jUs.val*(V D*B) ≤ B^jUs.val*(seg R jUs.val nvUs.val + (if jUs.val+nvUs.val=4 then c.val
             else W R (jUs.val+nvUs.val))*B^nvUs.val) :=
        Nat.mul_le_mul_left _ hc
      have hpow:B^(m+1)=B^jUs.val*B:=by
        rw[hj_eq,pow_succ]
      have e:V D*B^(m+1)=B^jUs.val*(V D*B):=by
        rw[hpow]; ring
      omega
    obtain⟨digit,rem,hdigit,hrem,hS_eq,hQ1_word,hQ1_out,
      hR1_out,hR1_head,hc1,hR1_eq⟩ :=
      a74 jUs nvUs R c D Q hnv (by omega) hDzero hDtop
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega)) hSlt _ hdiv
    dsimp only at hQ1_word hQ1_out hR1_out hR1_head hc1 hR1_eq hS_eq;apply ih iter1 R1 Q1 c1
    · rw[hiter1_start]; exact hstart
    · omega
    · omega
    ·
      have hVQ1:V Q1=V Q+digit*B^jUs.val:=by
        have h1:V Q1+W Q jUs.val*B^jUs.val = V Q+digit*B^jUs.val:=by
          rw[V_eq,V_eq]
          have hj4:jUs.val=0∨jUs.val=1∨jUs.val=2 ∨ jUs.val=3:=by omega
          rcases hj4 with hh|hh|hh|hh <;> rw[hh] at hQ1_word <;>
            simp[hh,hQ1_word,hQ1_out] <;> ring
        have hWQ:W Q jUs.val=0:=hqlo jUs.val (by omega)
        rw[hWQ] at h1;simpa using h1
      have hdecomp:=a72 (R:=R) (c:=c.val)
        (j:=jUs.val) (nv:=nvUs.val) (by omega)
        (fun i hi1 hi2 => habove i (by omega) hi2)
        (fun hh => hcarry (by omega))
      rw[heq,hVQ1]
      have hS_eq2:seg R jUs.val nvUs.val + (if jUs.val+nvUs.val=4 then c.val
           else W R (jUs.val+nvUs.val))*B^nvUs.val
          = digit*V D+rem:=hS_eq
      have hlow:seg R1 0 jUs.val=seg R 0 jUs.val:=by
        apply a21;intro t ht;exact hR1_out (0+t) (Or.inl (by omega))
      have e1:(V Q+digit*B^jUs.val)*V D = V Q*V D+digit*B^jUs.val*V D:=by ring
      have e2:B^jUs.val*(digit*V D+rem) = digit*B^jUs.val*V D+B^jUs.val*rem:=by ring
      have hdecomp2:c.val*B^4+V R = seg R 0 jUs.val+B^jUs.val*(seg R jUs.val nvUs.val + (if jUs.val+nvUs.val=4 then c.val
             else W R (jUs.val+nvUs.val))*B^nvUs.val):=hdecomp
      have hmulS:B^jUs.val*(seg R jUs.val nvUs.val + (if jUs.val+nvUs.val=4 then c.val
             else W R (jUs.val+nvUs.val))*B^nvUs.val)
          = B^jUs.val*(digit*V D+rem):=by
        rw[hS_eq2]
      omega
    ·
      have hlow_lt:seg R 0 jUs.val < B^jUs.val:=a18 R 0 jUs.val
      have hmul:B^jUs.val*rem ≤ B^jUs.val*(V D-1) := Nat.mul_le_mul_left _ (by omega)
      have hpow:B^m=B^jUs.val:=by rw[hj_eq]
      rw[hR1_eq]
      have h1:seg R 0 jUs.val+B^jUs.val*rem < B^jUs.val*V D:=by
        have hpos:0 < B^jUs.val:=Nat.pow_pos a22
        have hmul2:B^jUs.val*(V D-1)+B^jUs.val = B^jUs.val*V D:=by
          rw[Nat.mul_sub,mul_one,Nat.sub_add_cancel]
          have hle:B^jUs.val ≤ V D*B^jUs.val := Nat.le_mul_of_pos_left _ hVDpos
          have hcomm:V D*B^jUs.val=B^jUs.val*V D:=by ring
          omega
        omega
      have e:V D*B^m=B^jUs.val*V D:=by rw[hpow]; ring
      omega
    · intro i hi;rw[hQ1_out i (by omega)];exact hqlo i (by omega)
    · intro i hi1 hi2
      by_cases hie:i=jUs.val+nvUs.val
      · subst hie;exact hR1_head (jUs.val+nvUs.val) (le_refl _) hi2
      · rw[hR1_out i (Or.inr (by omega))];exact habove i (by omega) hi2
    · intro _;exact hc1
    · exact hrest35
theorem a76 (n d q r:U256) (return_remainder:Bool)
    (h:U256Muldiv.div n d return_remainder
      = Result.ok (q,r)) :
    V q=V n/V d∧V r=(if return_remainder then V n%V d else 0):=by
  unfold U256Muldiv.div at h
  obtain⟨dividend,hdividend,hrest36⟩:=a9 h
  try dsimp only at hrest36
  have hdividend_eq:dividend=n:=by
    have h2:=a10 (a12 n) hdividend
    exact h2
  rw[hdividend_eq] at hrest36
  obtain⟨quotient,hquotient,hrest37⟩:=a9 hrest36
  try dsimp only at hrest37
  have hquotient_post:=a10 (a50 0#u128 0#u128) hquotient
  have hVquotient:V quotient=0:=by
    rw[hquotient_post.2.2.2.2]; simp
  have hWquotient:∀ i, i < 4 → W quotient i=0:=by
    intro i hi
    have hi4:i=0∨i=1∨i=2∨i=3:=by omega
    rcases hi4 with hh|hh|hh|hh <;> subst hh <;>
      simp[hquotient_post]
  obtain⟨ndUs,hndUs,hrest38⟩:=a9 hrest37
  try dsimp only at hrest38
  obtain⟨nvUs,hnvUs,hrest39⟩:=a9 hrest38
  try dsimp only at hrest39
  have hnd_post:a51 n ndUs :=
    a10 (a53 n) hndUs
  have hnv_post:a51 d nvUs :=
    a10 (a53 d) hnvUs
  obtain⟨hnd_le,hVn_lt,hnd_or,hnd_zero,hnd_top⟩:=hnd_post
  obtain⟨hnv_le,hVd_lt,hnv_or,hnv_zero,hnv_top⟩:=hnv_post
  obtain⟨u,hu,hrest40⟩:=a9 hrest39
  try dsimp only at hrest40
  have hnv_ne:nvUs.val≠0:=by
    intro hc
    have hcond:nvUs=0#usize:=by
      apply Std.UScalar.eq_of_val_eq;simp[hc]
    simp only[Std.massert,hcond] at hu;simp at hu
  have hVd_pos:0 < V d:=by
    rcases hnv_or with hh|hh
    · omega
    · have hpow:0 < B^(nvUs.val-1):=Nat.pow_pos a22;omega
  have conclude:∀ (qq rr:Nat), V n=qq*V d+rr → rr < V d →
      V q=qq∧V r=(if return_remainder then rr else 0) →
      V q=V n/V d∧V r=(if return_remainder then V n%V d else 0):=by
    intro qq rr heq hrr hqr
    have hdm:=a32 hVd_pos heq hrr
    constructor
    · rw[hqr.1,hdm.1]
    · rw[hqr.2]
      by_cases hrr2:return_remainder <;> simp[hrr2,hdm.2]
  by_cases hnd0:ndUs.val=0
  · have hcond:ndUs=0#usize:=by
      apply Std.UScalar.eq_of_val_eq;simp[hnd0]
    rw[if_pos hcond] at hrest40
    have hres:=a11 hrest40
    injection hres with hq hr
    subst hq; subst hr
    have hVn0:V n=0:=by
      rw[hnd0] at hVn_lt;simp at hVn_lt;omega
    apply conclude 0 0
    · simp[hVn0]
    · exact hVd_pos
    · constructor <;> simp[hVquotient]
  have hcond_nd:ndUs≠0#usize:=by
    intro hc;apply hnd0
    have:=congrArg Std.UScalar.val hc
    simpa using this
  rw[if_neg hcond_nd] at hrest40
  by_cases hlt:ndUs.val < nvUs.val
  · have hcond:ndUs < nvUs:=by
      show ndUs.val < nvUs.val
      exact hlt
    rw[if_pos hcond] at hrest40
    have hVn_lt_Vd:V n < V d:=by
      rcases hnv_or with hh|hh
      · omega
      · have hpow:B^ndUs.val ≤ B^(nvUs.val-1):=by
          apply Nat.pow_le_pow_right (by simp[B]);omega
        omega
    by_cases hrr:return_remainder
    · rw[if_pos hrr] at hrest40
      have hres:=a11 hrest40
      injection hres with hq hr
      subst hq; subst hr;apply conclude 0 (V n)
      · simp
      · exact hVn_lt_Vd
      · constructor <;> simp[hVquotient,hrr]
    · rw[if_neg hrr] at hrest40
      have hres:=a11 hrest40
      injection hres with hq hr
      subst hq; subst hr;apply conclude 0 (V n)
      · simp
      · exact hVn_lt_Vd
      · constructor <;> simp[hVquotient,hrr]
  have hcond_lt:¬ ndUs < nvUs:=by
    show ¬ ndUs.val < nvUs.val
    omega
  rw[if_neg hcond_lt] at hrest40
  by_cases hnd3:ndUs.val < 3
  · have hcond:ndUs < 3#usize:=by
      show ndUs.val < (3#usize).val
      simp;exact hnd3
    rw[if_pos hcond] at hrest40
    obtain⟨r1,hr1,hrest41⟩:=a9 hrest40
    try dsimp only at hrest41
    obtain⟨dividend1,hdividend1,hrest42⟩:=a9 hrest41
    try dsimp only at hrest42
    have hdividend1_val:dividend1.val=V n:=by
      have hpost:=a10 (a54 n) hr1
      cases r1 with
      | Ok u =>
        have h1:=a11 hdividend1
        subst h1;exact hpost
      | Err e =>
        unfold core.result.Result.unwrap at hdividend1;simp at hdividend1
    obtain⟨r2,hr2,hrest43⟩:=a9 hrest42
    try dsimp only at hrest43
    obtain⟨divisor1,hdivisor1,hrest44⟩:=a9 hrest43
    try dsimp only at hrest44
    have hdivisor1_val:divisor1.val=V d:=by
      have hpost:=a10 (a54 d) hr2
      cases r2 with
      | Ok u =>
        have h1:=a11 hdivisor1
        subst h1;exact hpost
      | Err e =>
        unfold core.result.Result.unwrap at hdivisor1;simp at hdivisor1
    obtain⟨quotient1,hquotient1,hrest45⟩:=a9 hrest44
    try dsimp only at hrest45
    have hquotient1_val:quotient1.val=V n/V d:=by
      have:=a68 (by rw[hdivisor1_val]; omega) hquotient1
      rwa [hdividend1_val,hdivisor1_val] at this
    by_cases hrr:return_remainder
    · rw[if_pos hrr] at hrest45
      obtain⟨remainder,hremainder,hrest46⟩:=a9 hrest45
      try dsimp only at hrest46
      have hremainder_val:remainder.val=V n%V d:=by
        have:=a69 (by rw[hdivisor1_val]; omega) hremainder
        rwa [hdividend1_val,hdivisor1_val] at this
      obtain⟨um,hum,hrest47⟩:=a9 hrest46
      try dsimp only at hrest47
      obtain⟨um1,hum1,hrest48⟩:=a9 hrest47
      try dsimp only at hrest48
      have hres:=a11 hrest48
      injection hres with hq hr
      subst hq; subst hr
      have hum_post:=a10 (a50 0#u128 quotient1) hum
      have hum1_post:=a10 (a50 0#u128 remainder) hum1
      constructor
      · rw[hum_post.2.2.2.2,hquotient1_val]; simp
      · rw[hum1_post.2.2.2.2,hremainder_val]; simp[hrr]
    · rw[if_neg hrr] at hrest45
      obtain⟨um,hum,hrest49⟩:=a9 hrest45
      try dsimp only at hrest49
      have hres:=a11 hrest49
      injection hres with hq hr
      subst hq; subst hr
      have hum_post:=a10 (a50 0#u128 quotient1) hum
      constructor
      · rw[hum_post.2.2.2.2,hquotient1_val]; simp
      · simp[hVquotient,hrr]
  have hcond_nd3:¬ ndUs < 3#usize:=by
    show ¬ ndUs.val < (3#usize).val
    simp;omega
  rw[if_neg hcond_nd3] at hrest40
  by_cases hnv1:nvUs.val=1
  · have hcond:nvUs=1#usize:=by
      apply Std.UScalar.eq_of_val_eq;simp[hnv1]
    rw[if_pos hcond] at hrest40
    obtain⟨iter,hiter,hrest50⟩:=a9 hrest40
    try dsimp only at hrest50
    have hiter_eq:iter.iter.start.val=0∧iter.iter.end.val=ndUs.val:=by
      have h1:=a11 hiter
      subst h1;simp
    obtain⟨⟨quotient1,k⟩,hsingle,hrest51⟩:=a9 hrest50
    try dsimp only at hrest51
    have hWd0:W d 0=V d:=by
      have h1:V d=seg d 0 1 := a25' (by omega) (fun i hi1 hi2 => hnv_zero i (by omega) hi2)
      rw[h1];simp[seg]
    have hsingle_post:seg n 0 ndUs.val
        = seg quotient1 0 ndUs.val*W d 0+k.val
        ∧ k.val < W d 0
        ∧ ∀ i, ndUs.val ≤ i → i < 4 → W quotient1 i=0:=by
      have hspec:=a64 d n ndUs.val hnd_le
        (by rw[hWd0]; exact hVd_pos) iter quotient 0#u128 hiter_eq.1
        (by omega) (by simp[hWd0,hVd_pos])
        (by simp[seg,hiter_eq.2])
        (fun i hi => hWquotient i (by omega))
        (fun i hi1 hi2 => hWquotient i hi2)
      have:=a10 hspec hsingle
      exact this
    have hVn_seg:V n=seg n 0 ndUs.val :=
      a25' hnd_le hnd_zero
    have hVq1_seg:V quotient1=seg quotient1 0 ndUs.val :=
      a25' hnd_le hsingle_post.2.2
    by_cases hrr:return_remainder
    · simp only[hrr,↓reduceIte] at hrest51
      obtain⟨um,hum,hrest52⟩:=a9 hrest51
      try dsimp only at hrest52
      have hres:=a11 hrest52
      injection hres with hq hr
      subst hq; subst hr
      have hum_post:=a10 (a50 0#u128 k) hum
      apply conclude (V quotient1) k.val
      · rw[hVn_seg,hsingle_post.1,← hVq1_seg,hWd0]
      · rw[← hWd0]; exact hsingle_post.2.1
      · constructor
        · rfl
        · rw[hum_post.2.2.2.2]; simp[hrr]
    · simp only[hrr,↓reduceIte] at hrest51
      have hres:=a11 hrest51
      injection hres with hq hr
      subst hq; subst hr;apply conclude (V quotient1) k.val
      · rw[hVn_seg,hsingle_post.1,← hVq1_seg,hWd0]
      · rw[← hWd0]; exact hsingle_post.2.1
      · constructor
        · rfl
        · simp[hVquotient,hrr]
  have hcond_nv1:nvUs≠1#usize:=by
    intro hc;apply hnv1
    have:=congrArg Std.UScalar.val hc
    simpa using this
  rw[if_neg hcond_nv1] at hrest40
  have hnv2:2 ≤ nvUs.val:=by omega
  have hnd_ge:nvUs.val ≤ ndUs.val:=by omega
  obtain⟨i,hi,hrest53⟩:=a9 hrest40
  try dsimp only at hrest53
  have hi_val:i.val=nvUs.val-1:=by
    have:=(a66 hi).1
    simp at this;omega
  obtain⟨i1,hi1,hrest54⟩:=a9 hrest53
  try dsimp only at hrest54
  have hi1_val:i1.val=W d (nvUs.val-1):=by
    have:=a10 (a13 d i (by omega)) hi1
    rwa [hi_val] at this
  obtain⟨s,hs,hrest55⟩:=a9 hrest54
  try dsimp only at hrest55
  have hs_eq:s=core.num.U64.leading_zeros i1:=by
    simp only[Std.lift] at hs
    have h1:=a11 hs
    exact h1.symm
  have hs_post:=a31 i1 (by
    rw[hi1_val];exact hnv_top (by omega))
  rw[← hs_eq] at hs_post
  obtain⟨hs_lt,hs_lo,hs_hi⟩:=hs_post
  rw[hi1_val] at hs_lo hs_hi
  obtain⟨i2,hi2,hrest56⟩:=a9 hrest55
  try dsimp only at hrest56
  have hi2_val:i2.val=ndUs.val-1:=by
    have:=(a66 hi2).1
    simp at this;omega
  obtain⟨i3,hi3,hrest57⟩:=a9 hrest56
  try dsimp only at hrest57
  have hi3_val:i3.val=W n (ndUs.val-1):=by
    have:=a10 (a13 n i2 (by omega)) hi3
    rwa [hi2_val] at this
  obtain⟨b,hb,hrest58⟩:=a9 hrest57
  try dsimp only at hrest58
  have hb_eq:b=core.num.U64.leading_zeros i3:=by
    simp only[Std.lift] at hb
    have h1:=a11 hb
    exact h1.symm
  have hb_post:=a31 i3 (by
    rw[hi3_val];exact hnd_top (by omega))
  rw[← hb_eq] at hb_post
  obtain⟨hb_lt,hb_lo,hb_hi⟩:=hb_post
  rw[hi3_val] at hb_lo hb_hi
  obtain⟨⟨dividend1,carry⟩,hcarry_branch,hrest59⟩:=a9 hrest58
  try dsimp only at hrest59
  have hdividend1_eq:dividend1=n:=by
    by_cases hnd4:ndUs.val=4
    · have hcond:ndUs=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hnd4,a37]
      rw[if_pos hcond] at hcarry_branch
      by_cases hbs:b.val < s.val
      · have hcond2:b < s:=by
          show b.val < s.val
          exact hbs
        rw[if_pos hcond2] at hcarry_branch
        obtain⟨i4,hi4,hcarry_branchrest1⟩:=a9 hcarry_branch
        try dsimp only at hrest59
        obtain⟨i5,hi5,hcarry_branchrest2⟩:=a9 hcarry_branchrest1
        try dsimp only at hrest59
        obtain⟨carry1,hcarry1,hcarry_branchrest3⟩:=a9 hcarry_branchrest2
        try dsimp only at hrest59
        have h1:=a11 hcarry_branchrest3
        injection h1 with h2 h3
        exact h2.symm
      · have hcond2:¬ b < s:=by
          show ¬ b.val < s.val
          omega
        rw[if_neg hcond2] at hcarry_branch
        have h1:=a11 hcarry_branch
        injection h1 with h2 h3
        exact h2.symm
    · have hcond:ndUs ≠ NUM_WORDS:=by
        intro hc;apply hnd4
        have:=congrArg Std.UScalar.val hc
        simp[a37] at this;omega
      rw[if_neg hcond] at hcarry_branch
      have h1:=a11 hcarry_branch
      injection h1 with h2 h3
      exact h2.symm
  rw[hdividend1_eq] at hrest59
  have hcarry_val:carry.val =
      if ndUs.val=4∧b.val < s.val
      then W n (ndUs.val-1)/2^(64-s.val) else 0:=by
    by_cases hnd4:ndUs.val=4
    · have hcond:ndUs=NUM_WORDS:=by
        apply Std.UScalar.eq_of_val_eq;simp[hnd4,a37]
      rw[if_pos hcond] at hcarry_branch
      by_cases hbs:b.val < s.val
      · have hcond2:b < s:=by
          show b.val < s.val
          exact hbs
        rw[if_pos hcond2] at hcarry_branch
        obtain⟨i4,hi4,hcarry_branchrest4⟩:=a9 hcarry_branch
        try dsimp only at hrest59
        obtain⟨i5,hi5,hcarry_branchrest5⟩:=a9 hcarry_branchrest4
        try dsimp only at hrest59
        obtain⟨carry1,hcarry1,hcarry_branchrest6⟩:=a9 hcarry_branchrest5
        try dsimp only at hrest59
        have h1:=a11 hcarry_branchrest6
        injection h1 with h2 h3
        subst h3
        have hi4_val:i4.val=W n (ndUs.val-1):=by
          have hspec:Std.Array.index_usize n.items i2
              ⦃ r => r.val=W n i2.val ⦄:=by
            have _:=@a12
            have _:=@a13
            have _:=@a14
            have _:=@a15
            have _:=@a30
            have _:=@a39
            have _:=@a40
            have _:=@a41
            have _:=@a42
            have _:=@a44
            have _:=@a50
            have _:=@a53
            have _:=@a54
            have _:=@a56
            have _:=@a57
            have _:=@a59
            have _:=@a60
            have _:=@a61
            have _:=@a64
            step*
            have e1:r.val=W n i2.val:=by
              rw[r_post];exact (a29 n i2.val (by omega)).symm
            rw[e1,hi2_val]
          have:=a10 hspec hi4
          rwa [hi2_val] at this
        have hi5_val:i5.val=64-s.val:=by
          have:=(a66 hi5).1
          simp[a36] at this;omega
        have:=a70 (by omega) hcarry1
        rw[hi4_val,hi5_val] at this;simp[hnd4,hbs,this]
      · have hcond2:¬ b < s:=by
          show ¬ b.val < s.val
          omega
        rw[if_neg hcond2] at hcarry_branch
        have h1:=a11 hcarry_branch
        injection h1 with h2 h3
        subst h3;simp[hnd4,hbs]
    · have hcond:ndUs ≠ NUM_WORDS:=by
        intro hc;apply hnd4
        have:=congrArg Std.UScalar.val hc
        simp[a37] at this;omega
      rw[if_neg hcond] at hcarry_branch
      have h1:=a11 hcarry_branch
      injection h1 with h2 h3
      subst h3;simp[hnd4]
  obtain⟨dividend2,hdividend2,hrest60⟩:=a9 hrest59
  try dsimp only at hrest60
  obtain⟨divisor1,hdivisor1,hrest61⟩:=a9 hrest60
  try dsimp only at hrest61
  have hdiv2_post:=a10 (a62 n s hs_lt) hdividend2
  have hdivisor1_post:=a10 (a62 d s hs_lt) hdivisor1
  have hVd_shift_lt:V d*2^s.val < B^4:=by
    have htop_bound:V d < B^(nvUs.val-1)*2^(64-s.val):=by
      have hsplit:V d=seg d 0 (nvUs.val-1) + B^(nvUs.val-1)*W d (nvUs.val-1):=by
        have h1:V d=seg d 0 nvUs.val := a25' hnv_le hnv_zero
        rw[h1]
        have e:nvUs.val=(nvUs.val-1)+1:=by omega
        conv_lhs => rw[e]
        rw[a17];simp;ring
      have hlow:seg d 0 (nvUs.val-1) < B^(nvUs.val-1) := a18 d 0 _
      have hmul:B^(nvUs.val-1)*W d (nvUs.val-1) ≤ B^(nvUs.val-1)*(2^(64-s.val)-1) := Nat.mul_le_mul_left _ (by omega)
      have hpos:0 < B^(nvUs.val-1):=Nat.pow_pos a22
      nlinarith [hsplit,hlow,hmul,hpos,hs_hi]
    have hpow:2^(64-s.val)*2^s.val=B:=by
      rw[← pow_add]
      have e:64-s.val+s.val=64:=by omega
      rw[e]
      rfl
    have h1:V d*2^s.val
        < B^(nvUs.val-1)*2^(64-s.val)*2^s.val :=
      Nat.mul_lt_mul_of_lt_of_le htop_bound (le_refl _) (by positivity)
    have h2:B^(nvUs.val-1)*2^(64-s.val)*2^s.val
        = B^nvUs.val:=by
      have e1:B^(nvUs.val-1)*B=B^nvUs.val:=by
        rw[← pow_succ]
        congr 1
        omega
      calc B^(nvUs.val-1)*2^(64-s.val)*2^s.val
          = B^(nvUs.val-1)*(2^(64-s.val)*2^s.val):=by ring
      _=B^(nvUs.val-1)*B:=by rw[hpow]
      _=B^nvUs.val:=e1
    have h3:B^nvUs.val ≤ B^4:=by
      apply Nat.pow_le_pow_right (by simp[B]) hnv_le
    omega
  have hVdivisor1:V divisor1=V d*2^s.val:=by
    rw[hdivisor1_post.1,Nat.mod_eq_of_lt hVd_shift_lt]
  have hdivisor1_zero:∀ i, nvUs.val ≤ i → i < 4 → W divisor1 i=0:=by
    intro i hi1 hi2;rw[hdivisor1_post.2.2 i hi2]
    by_cases hs0:s.val=0
    · simp[hs0,hnv_zero i hi1 hi2,Nat.mod_eq_of_lt (W_lt d i)]
    · have hWi:W d i=0:=hnv_zero i hi1 hi2
      by_cases hie:i=nvUs.val
      · subst hie
        have hdiv0:W d (nvUs.val-1)/2^(64-s.val)=0 := Nat.div_eq_of_lt hs_hi
        simp[hWi,hs0,hdiv0,show nvUs.val≠0 by omega]
      · have hWi1:W d (i-1)=0:=hnv_zero (i-1) (by omega) (by omega);simp[hWi,hs0,hWi1,show i≠0 by omega]
  have hdivisor1_top:B≤2*W divisor1 (nvUs.val-1):=by
    rw[hdivisor1_post.2.2 (nvUs.val-1) (by omega)]
    by_cases hs0:s.val=0
    · simp[hs0,Nat.mod_eq_of_lt (W_lt d _)]
      have h1:2^63 ≤ W d (nvUs.val-1):=by
        have:=hs_lo
        simp[hs0] at this;exact this
      have hB2:B=2*2^63:=by simp[B]
      omega
    · have hmod:(W d (nvUs.val-1)*2^s.val)%B
          = W d (nvUs.val-1)*2^s.val:=by
        apply Nat.mod_eq_of_lt
        have h1:W d (nvUs.val-1)*2^s.val < 2^(64-s.val)*2^s.val := Nat.mul_lt_mul_of_lt_of_le hs_hi (le_refl _) (by positivity)
        have hpow:2^(64-s.val)*2^s.val=B:=by
          rw[← pow_add]
          have e:64-s.val+s.val=64:=by omega
          rw[e]
          rfl
        omega
      simp[hs0,hmod,show nvUs.val-1≠0 by omega]
      have h1:2^63 ≤ W d (nvUs.val-1)*2^s.val:=by
        have h2:2^(63-s.val)*2^s.val ≤ W d (nvUs.val-1)*2^s.val := Nat.mul_le_mul_right _ hs_lo
        have hpow:2^(63-s.val)*2^s.val=2^63:=by
          rw[← pow_add]
          congr 1
          omega
        omega
      have hB2:B=2*2^63:=by simp[B]
      calc B=2*2^63:=hB2
      _≤2*(W d (nvUs.val-1)*2^s.val) := Nat.mul_le_mul_left 2 h1
      _≤2*(W d (nvUs.val-1)*2^s.val + W d (nvUs.val-1-1)/2^(64-s.val)) := Nat.mul_le_mul_left 2 (Nat.le_add_right _ _)
  have hU0:carry.val*B^4+V dividend2=V n*2^s.val:=by
    rw[hdiv2_post.1]
    by_cases hcase:ndUs.val=4∧b.val < s.val
    · obtain⟨hnd4,hbs⟩:=hcase
      rw[hcarry_val];simp[hnd4,hbs]
      have hsplit:V n=seg n 0 3+B^3*W n 3:=by
        rw[a20]
        have e:(4:Nat)=3+1:=rfl
        conv_lhs => rw[e]
        rw[a17];simp;ring
      have hlow:seg n 0 3 < B^3:=a18 n 0 3
      have htop3:W n (ndUs.val-1)=W n 3:=by
        congr 2
        omega
      have hdivmod:=a32 (a:=V n*2^s.val)
        (b:=B^4) (q:=W n 3/2^(64-s.val))
        (r:=(V n*2^s.val)%B^4) (Nat.pow_pos a22)
        (by
          have hpow1:2^(64-s.val)*2^s.val=B:=by
            rw[← pow_add]
            have e:64-s.val+s.val=64:=by omega
            rw[e]
            rfl
          have hcle:W n 3/2^(64-s.val)*2^(64-s.val) ≤ W n 3 := Nat.div_mul_le_self _ _
          have hclt:W n 3 < (W n 3/2^(64-s.val)+1) * 2^(64-s.val):=by
            have h1:=Nat.div_add_mod (W n 3) (2^(64-s.val))
            have h2:W n 3%2^(64-s.val) < 2^(64-s.val) := Nat.mod_lt _ (by positivity)
            have e:(W n 3/2^(64-s.val)+1)*2^(64-s.val) = W n 3/2^(64-s.val)*2^(64-s.val) + 2^(64-s.val):=by ring
            rw[e]
            have hcomm:W n 3/2^(64-s.val)*2^(64-s.val) = 2^(64-s.val)*(W n 3/2^(64-s.val)):=by ring
            omega
          have hB4:B^4=B^3*B:=by ring
          have hmod_lt:(V n*2^s.val)%B^4 < B^4 := Nat.mod_lt _ (Nat.pow_pos a22)
          have hdm:=Nat.div_add_mod (V n*2^s.val) (B^4)
          have hq_eq:V n*2^s.val/B^4 = W n 3/2^(64-s.val):=by
            apply Nat.div_eq_of_lt_le
            ·
              have h1:W n 3/2^(64-s.val)*B^4 = (W n 3/2^(64-s.val)*2^(64-s.val)) * B^3*2^s.val:=by
                rw[hB4]
                have h2:W n 3/2^(64-s.val)*B = W n 3/2^(64-s.val)*2^(64-s.val) * 2^s.val:=by
                  calc W n 3/2^(64-s.val)*B
                      = W n 3/2^(64-s.val) * (2^(64-s.val)*2^s.val):=by rw[hpow1]
                  _=W n 3/2^(64-s.val)*2^(64-s.val) * 2^s.val:=by ring
                calc W n 3/2^(64-s.val)*(B^3*B)
                    = B^3*(W n 3/2^(64-s.val)*B):=by ring
                _=B^3*(W n 3/2^(64-s.val) * 2^(64-s.val)*2^s.val):=by rw[h2]
                _=(W n 3/2^(64-s.val)*2^(64-s.val)) * B^3*2^s.val:=by ring
              rw[h1,hsplit]
              have h2:(W n 3/2^(64-s.val)*2^(64-s.val)) * B^3*2^s.val ≤ W n 3*B^3*2^s.val:=by
                apply Nat.mul_le_mul_right;apply Nat.mul_le_mul_right;exact hcle
              nlinarith [h2]
            ·
              have h1:V n < B^3*(W n 3+1):=by
                rw[hsplit];nlinarith [hlow]
              have h2:W n 3+1≤(W n 3/2^(64-s.val)+1) * 2^(64-s.val):=by omega
              have h3:V n*2^s.val < B^3*((W n 3/2^(64-s.val)+1) * 2^(64-s.val))*2^s.val:=by
                apply Nat.mul_lt_mul_of_lt_of_le _ (le_refl _)
                  (by positivity)
                calc V n < B^3*(W n 3+1):=h1
                _ ≤ B^3*((W n 3/2^(64-s.val)+1) * 2^(64-s.val)) := Nat.mul_le_mul_left _ h2
              have h4:B^3*((W n 3/2^(64-s.val)+1) * 2^(64-s.val))*2^s.val = (W n 3/2^(64-s.val)+1)*B^4:=by
                rw[hB4]
                have:(W n 3/2^(64-s.val)+1) * 2^(64-s.val)*2^s.val = (W n 3/2^(64-s.val)+1)*B:=by
                  calc (W n 3/2^(64-s.val)+1)
                        * 2^(64-s.val)*2^s.val
                      = (W n 3/2^(64-s.val)+1) * (2^(64-s.val)*2^s.val):=by ring
                  _=(W n 3/2^(64-s.val)+1)*B:=by rw[hpow1]
                calc B^3*((W n 3/2^(64-s.val)+1)
                        * 2^(64-s.val))*2^s.val
                    = B^3*((W n 3/2^(64-s.val)+1) * 2^(64-s.val)*2^s.val):=by ring
                _=B^3*((W n 3/2^(64-s.val)+1)*B):=by
                      rw[this]
                _=(W n 3/2^(64-s.val)+1)*(B^3*B):=by ring
              rw[h4] at h3;exact h3
          have hcomm:W n 3/2^(64-s.val)*B^4 = B^4*(V n*2^s.val/B^4):=by
            rw[hq_eq]; ring
          omega)
        (Nat.mod_lt _ (Nat.pow_pos a22))
      have hdm2:=Nat.div_add_mod (V n*2^s.val) (B^4)
      rw[hdivmod.1] at hdm2
      have hcomm:B^4*(W n 3/2^(64-s.val)) = W n 3/2^(64-s.val)*B^4:=by ring
      omega
    · have hcarry0:carry.val=0:=by
        rw[hcarry_val];simp[hcase]
      rw[hcarry0];simp only[zero_mul,zero_add];rw[Nat.mod_eq_of_lt]
      by_cases hnd4:ndUs.val=4
      · have hbs:s.val ≤ b.val:=by
          by_contra hc
          push Not at hc
          exact hcase ⟨hnd4,hc⟩
        have htop_bound:V n < B^3*2^(64-b.val):=by
          have hsplit:V n=seg n 0 3+B^3*W n 3:=by
            rw[a20]
            have e:(4:Nat)=3+1:=rfl
            conv_lhs => rw[e]
            rw[a17];simp;ring
          have hlow:seg n 0 3 < B^3:=a18 n 0 3
          have htop3:W n (ndUs.val-1)=W n 3:=by
            congr 2
            omega
          rw[htop3] at hb_hi
          have hmul:B^3*W n 3 ≤ B^3*(2^(64-b.val)-1) := Nat.mul_le_mul_left _ (by omega)
          have hpos:0 < B^3:=Nat.pow_pos a22
          nlinarith [hsplit,hlow,hmul,hpos,hb_hi]
        have h1:V n*2^s.val < B^3*2^(64-b.val)*2^s.val := Nat.mul_lt_mul_of_lt_of_le htop_bound (le_refl _)
            (by positivity)
        have h2:B^3*2^(64-b.val)*2^s.val ≤ B^4:=by
          have hpow:2^(64-b.val)*2^s.val ≤ B:=by
            have e1:2^(64-b.val)*2^s.val = 2^(64-b.val+s.val):=by rw[← pow_add]
            have e2:64-b.val+s.val≤64:=by omega
            have e3:(2:Nat)^(64-b.val+s.val)≤2^64 := Nat.pow_le_pow_right (by norm_num) e2
            simp[B] at e3 ⊢;omega
          calc B^3*2^(64-b.val)*2^s.val
              = B^3*(2^(64-b.val)*2^s.val):=by ring
          _ ≤ B^3*B:=Nat.mul_le_mul_left _ hpow
          _=B^4:=by ring
        omega
      · have hVn_lt2:V n < B^3:=by
          have hpow:B^ndUs.val ≤ B^3:=by
            apply Nat.pow_le_pow_right (by simp[B]);omega
          omega
        have h1:V n*2^s.val < B^3*2^63:=by
          have h2:V n*2^s.val ≤ V n*2^63 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num)
              (by omega))
          have h3:V n*2^63 < B^3*2^63 := Nat.mul_lt_mul_of_lt_of_le hVn_lt2 (le_refl _)
              (by positivity)
          omega
        have h2:B^3*2^63 < B^4:=by
          norm_num [B]
        exact lt_trans h1 h2
  obtain⟨i4,hi4,hrest62⟩:=a9 hrest61
  try dsimp only at hrest62
  have hi4_val:i4.val=ndUs.val-nvUs.val:=(a66 hi4).1
  obtain⟨i5,hi5,hrest63⟩:=a9 hrest62
  try dsimp only at hrest63
  have hi5_val:i5.val=ndUs.val-nvUs.val+1:=by
    have h5:=a65 hi5
    rw[h5,hi4_val]
    rfl
  obtain⟨iter,hiter,hrest64⟩:=a9 hrest63
  try dsimp only at hrest64
  have hiter_eq:iter.iter.start.val=0
      ∧ iter.iter.end.val=ndUs.val-nvUs.val+1:=by
    have h1:=a11 hiter
    subst h1;exact⟨rfl,hi5_val⟩
  obtain⟨⟨dividend3,quotient1⟩,houter,hrest65⟩:=a9 hrest64
  try dsimp only at hrest65
  have houter_post:V n*2^s.val
        = V quotient1*V divisor1+V dividend3
      ∧ V dividend3 < V divisor1:=by
    have hspec:=a75 divisor1 nvUs (V n*2^s.val) hnv2
      hdivisor1_zero hdivisor1_top (by rw[hVdivisor1]; exact Nat.mul_pos hVd_pos (by positivity))
      (ndUs.val-nvUs.val+1) iter dividend2 quotient carry
      hiter_eq.1 hiter_eq.2 (by omega)
      (by rw[hVquotient]; simp[hU0])
      (by
        rw[hU0,hVdivisor1]
        have h1:V n < B^ndUs.val:=hVn_lt
        have h2:B^(nvUs.val-1) ≤ V d:=by
          rcases hnv_or with hh|hh
          · omega
          · exact hh
        have h3:B^ndUs.val = B^(nvUs.val-1)*B^(ndUs.val-nvUs.val+1):=by
          rw[← pow_add]
          congr 1
          omega
        have h4:V n*2^s.val < B^(nvUs.val-1)*B^(ndUs.val-nvUs.val+1) * 2^s.val := Nat.mul_lt_mul_of_lt_of_le (by omega) (le_refl _)
            (by positivity)
        have h5:B^(nvUs.val-1)*B^(ndUs.val-nvUs.val+1) * 2^s.val ≤ V d*2^s.val*B^(ndUs.val-nvUs.val+1):=by
          have h6:B^(nvUs.val-1)*2^s.val ≤ V d*2^s.val := Nat.mul_le_mul_right _ h2
          have h7:B^(nvUs.val-1)*B^(ndUs.val-nvUs.val+1) * 2^s.val = (B^(nvUs.val-1)*2^s.val) * B^(ndUs.val-nvUs.val+1):=by ring
          have h8:V d*2^s.val*B^(ndUs.val-nvUs.val+1) = (V d*2^s.val)*B^(ndUs.val-nvUs.val+1):=by ring
          rw[h7,h8];exact Nat.mul_le_mul_right _ h6
        omega)
      (fun i hi => hWquotient i (by omega))
      (fun i hi1 hi2 => by
        rw[hdiv2_post.2.2 i hi2]
        by_cases hs0:s.val=0
        · simp[hs0,hnd_zero i (by omega) hi2, Nat.mod_eq_of_lt (W_lt n i)]
        · have hWi:W n i=0:=hnd_zero i (by omega) hi2
          have hWi1:W n (i-1)=0 := hnd_zero (i-1) (by omega) (by omega)
          simp[hWi,hs0,hWi1,show i≠0 by omega])
      (fun hh => by
        rw[hcarry_val];simp[show ¬ (ndUs.val=4∧b.val < s.val) by omega])
      (dividend3,quotient1) houter
    exact hspec
  rw[hVdivisor1] at houter_post
  obtain⟨r0, hr0_eq, hr0_lt⟩:∃ r0, V n=V quotient1*V d+r0
      ∧ r0 < V d:=by
    have hdiv:2^s.val ∣ V dividend3:=by
      use V n-V quotient1*V d
      have h1:V quotient1*V d ≤ V n:=by
        by_contra hc
        push Not at hc
        have h2:V n*2^s.val < V quotient1*V d*2^s.val := Nat.mul_lt_mul_of_lt_of_le hc (le_refl _) (by positivity)
        have h3:V quotient1*(V d*2^s.val) = V quotient1*V d*2^s.val:=by ring
        omega
      have h2:V dividend3 = (V n-V quotient1*V d)*2^s.val:=by
        have h3:V quotient1*(V d*2^s.val) = (V quotient1*V d)*2^s.val:=by ring
        have h4:(V n-V quotient1*V d)*2^s.val = V n*2^s.val-V quotient1*V d*2^s.val:=by
          rw[Nat.sub_mul]
        omega
      rw[h2];ring
    obtain⟨r0,hr0⟩:=hdiv
    refine⟨r0,?_,?_⟩
    · have h1:V n*2^s.val
          = (V quotient1*V d+r0)*2^s.val:=by
        rw[hr0] at houter_post
        have h2:V quotient1*(V d*2^s.val) = (V quotient1*V d)*2^s.val:=by ring
        have h3:(V quotient1*V d+r0)*2^s.val = V quotient1*V d*2^s.val+2^s.val*r0:=by ring
        omega
      exact Nat.eq_of_mul_eq_mul_right (by positivity) h1
    · rw[hr0] at houter_post
      have h1:2^s.val*r0 < 2^s.val*V d:=by
        have h2:V d*2^s.val=2^s.val*V d:=by ring
        omega
      exact Nat.lt_of_mul_lt_mul_left h1
  by_cases hrr:return_remainder
  · simp only[hrr,↓reduceIte] at hrest65
    obtain⟨dividend4,hdividend4,hrest66⟩:=a9 hrest65
    try dsimp only at hrest66
    have hres:=a11 hrest66
    injection hres with hq hr
    subst hq; subst hr
    have hdiv4_post:=a10 (a63 dividend3 s hs_lt)
      hdividend4
    apply conclude (V quotient1) r0 hr0_eq hr0_lt;constructor
    · rfl
    · rw[hdiv4_post.1]
      have h1:V dividend3=r0*2^s.val:=by
        have h2:V quotient1*(V d*2^s.val) = (V quotient1*V d)*2^s.val:=by ring
        have h3:(V quotient1*V d+r0)*2^s.val = V quotient1*V d*2^s.val+r0*2^s.val:=by ring
        have h4:V n*2^s.val = (V quotient1*V d+r0)*2^s.val:=by
          rw[hr0_eq]
        omega
      rw[h1];simp[hrr,Nat.mul_div_cancel _ (show 0 < 2^s.val by positivity)]
  · simp only[hrr,↓reduceIte] at hrest65
    have hres:=a11 hrest65
    injection hres with hq hr
    subst hq; subst hr;apply conclude (V quotient1) r0 hr0_eq hr0_lt;constructor
    · rfl
    · simp[hVquotient,hrr]
end B030
namespace B033
open B030
theorem a77 (a b:U256) :
    add a b ⦃ z => V z=(V a+V b)%B^4 ⦄:=by
  unfold add add_loop
    NUM_WORDS
  have _:=@a50
  step*;apply loop.spec_decr_nat
    (measure:=fun p:core.ops.range.Range Usize × U256 × U128 =>
      4-p.1.start.val)
    (inv:=fun p:core.ops.range.Range Usize × U256 × U128 =>
      p.1.end.val=4∧p.1.start.val≤4∧p.2.2.val≤1 ∧
      seg p.2.1 0 p.1.start.val+p.2.2.val*B^p.1.start.val = seg a 0 p.1.start.val+seg b 0 p.1.start.val ∧
      ∀ j, p.1.start.val ≤ j → W p.2.1 j=0)
  · intro p hinv
    obtain⟨hend,hstart,hcarry,hseg,hzero⟩:=hinv
    unfold add_loop.body;apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_spec p.1)
    rintro ⟨o,iter1⟩ ⟨ho,hend1⟩
    by_cases hlt:p.1.start.val < p.1.end.val
    · simp only[hlt,if_true] at ho
      obtain⟨rfl,hstart1⟩:=ho
      have _:=@a14
      have _:=@a15
      have _:=@a41
      have _:=@a40
      step*
      · have h1:x.val < B:=by rw[x_post]; exact W_lt a _
        have h2:y.val < B:=by rw[y_post]; exact W_lt b _
        have hmax:U128.max=2^128-1:=by
          simp[U128.max,Std.UScalar.max,U128.numBits]
        rw[hmax];unfold B at h1 h2;omega
      · have h1:x.val < B:=by rw[x_post]; exact W_lt a _
        have h2:y.val < B:=by rw[y_post]; exact W_lt b _
        have hmax:U128.max=2^128-1:=by
          simp[U128.max,Std.UScalar.max,U128.numBits]
        rw[hmax]
        have hi1:i1.val < 2^65:=by
          rw[i1_post];unfold B at h1 h2;omega
        calc i1.val+p.2.2.val≤2^65:=by omega
        _≤2^128-1:=by norm_num
      refine⟨by rw[hend1]; exact hend,by omega,by
        rw[carry1_post,t_post,i1_post,x_post,y_post]
        have h1:=W_lt a p.1.start.val
        have h2:=W_lt b p.1.start.val
        have hlt:W a p.1.start.val+W b p.1.start.val+p.2.2.val < 2*B:=by
          omega
        have hdivlt:(W a p.1.start.val+W b p.1.start.val+p.2.2.val)/B < 2 := Nat.div_lt_iff_lt_mul a22 |>.mpr hlt
        exact Nat.le_of_lt_succ hdivlt,?_,?_,by omega⟩
      · have hseg1:seg result1 0 (p.1.start.val+1) = seg p.2.1 0 p.1.start.val+W result1 p.1.start.val*B^p.1.start.val:=by
          rw[a17]; simp only[zero_add]
          congr 1
          apply a21;intro t ht;apply result1_post1;omega
        have hx:seg a 0 (p.1.start.val+1) = seg a 0 p.1.start.val+W a p.1.start.val*B^p.1.start.val:=by
          rw[a17]; simp only[zero_add]
        have hy:seg b 0 (p.1.start.val+1) = seg b 0 p.1.start.val+W b p.1.start.val*B^p.1.start.val:=by
          rw[a17]; simp only[zero_add]
        rw[hstart1,hseg1,hx,hy]
        have hWx:W a p.1.start.val < B:=W_lt a _
        have hWy:W b p.1.start.val < B:=W_lt b _
        have hB:B=2^64:=rfl
        have ht:t.val=W a p.1.start.val+W b p.1.start.val+p.2.2.val:=by
          rw[t_post,i1_post,x_post,y_post]
        have hdivmod:B*(t.val/B)+t.val%B=t.val := Nat.div_add_mod t.val B
        have hpow:B^(p.1.start.val+1)=B*B^p.1.start.val:=by
          rw[pow_succ]; ring
        rw[hpow]
        have hWres:W result1 p.1.start.val=t.val%B:=by
          rw[result1_post,i2_post]
        have hcarry1:carry1.val=t.val/B:=carry1_post
        have hprod:(B*(t.val/B)+t.val%B)*B^p.1.start.val = t.val*B^p.1.start.val:=by rw[hdivmod]
        have htprod:t.val*B^p.1.start.val = (W a p.1.start.val+W b p.1.start.val+p.2.2.val) * B^p.1.start.val:=by rw[ht]
        rw[hWres,hcarry1]
        have hprod2:(t.val%B)*B^p.1.start.val + (t.val/B)*(B*B^p.1.start.val) = (W a p.1.start.val+W b p.1.start.val+p.2.2.val) * B^p.1.start.val:=by
          have h:=hprod
          rw[htprod] at h;nlinarith [h]
        linarith [hseg,hprod2]
      · intro j hj
        by_cases hjj:j=p.1.start.val
        · subst hjj; omega
        · have h:=result1_post1 j hjj;rw[h];exact hzero j (by omega)
    · simp only[hlt,if_false] at ho
      obtain⟨rfl,hstart1⟩:=ho
      have hstart4:p.1.start.val=4:=by omega
      refine (WP.spec_ok _).mpr ?_;show V p.2.1=(V a+V b)%B^4
      have hV:V p.2.1=seg p.2.1 0 4:=a20 _
      have hx:V a=seg a 0 4:=a20 _
      have hy:V b=seg b 0 4:=a20 _
      rw[hstart4] at hseg;rw[hV,hx,hy]
      have hlt:=a18 p.2.1 0 4
      have hmod:(seg a 0 4+seg b 0 4)%B^4=seg p.2.1 0 4:=by
        rw[← hseg];rw[Nat.add_comm (seg p.2.1 0 4) (p.2.2.val*B^4), Nat.mul_comm p.2.2.val (B^4),Nat.mul_add_mod];exact Nat.mod_eq_of_lt hlt
      omega
  · refine⟨by simp,by simp,by simp,by simp[seg],?_⟩;intro j hj
    by_cases hj4:j < 4
    · have hjj:j=0∨j=1∨j=2∨j=3:=by omega
      rcases hjj with rfl|rfl|rfl|rfl <;>
        simp[result_post,result_post1,result_post2,result_post3]
    · show W result j=0;simp[W,a7 result,hj4]
theorem a78 (a b:U256) :
    sub a b ⦃ z =>
      V z=(V a+B^4-V b)%B^4 ⦄:=by
  unfold sub sub_loop
    NUM_WORDS
  have _:=@a50
  step*;apply loop.spec_decr_nat
    (measure:=fun p:core.ops.range.Range Usize × U256 × U64 =>
      4-p.1.start.val)
    (inv:=fun p:core.ops.range.Range Usize × U256 × U64 =>
      p.1.end.val=4∧p.1.start.val≤4∧p.2.2.val≤1 ∧
      seg p.2.1 0 p.1.start.val+seg b 0 p.1.start.val+B^p.1.start.val = seg a 0 p.1.start.val+(p.2.2.val+1)*B^p.1.start.val ∧
      ∀ j, p.1.start.val ≤ j → W p.2.1 j=0)
  · intro p hinv
    obtain⟨hend,hstart,hcarry,hseg,hzero⟩:=hinv
    unfold sub_loop.body;apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_spec p.1)
    rintro ⟨o,iter1⟩ ⟨ho,hend1⟩
    by_cases hlt:p.1.start.val < p.1.end.val
    · simp only[hlt,if_true] at ho
      obtain⟨rfl,hstart1⟩:=ho
      have _:=@a13
      have _:=@a15
      step*
      all_goals
        refine⟨by rw[hend1]; exact hend,by omega,by simp,?_,?_,by omega⟩
        · have hseg1:seg result1 0 (p.1.start.val+1) = seg p.2.1 0 p.1.start.val+W result1 p.1.start.val*B^p.1.start.val:=by
            rw[a17]; simp only[zero_add]
            congr 1
            apply a21;intro t ht;apply result1_post1;omega
          have ha1:seg a 0 (p.1.start.val+1) = seg a 0 p.1.start.val+W a p.1.start.val*B^p.1.start.val:=by
            rw[a17]; simp only[zero_add]
          have hb1:seg b 0 (p.1.start.val+1) = seg b 0 p.1.start.val+W b p.1.start.val*B^p.1.start.val:=by
            rw[a17]; simp only[zero_add]
          rw[hstart1,hseg1,ha1,hb1]
          have hWa:=W_lt a p.1.start.val
          have hWb:=W_lt b p.1.start.val
          have ht1:t1.val+W b p.1.start.val+p.2.2.val = W a p.1.start.val+(if overflowing0 || overflowing1 then B else 0):=by
            have hxB:x.val < B:=by rw[x_post]; exact W_lt a _
            have hyB:y.val < B:=by rw[y_post]; exact W_lt b _
            have ht0B:t0.val < B:=by
              have h:=t0.hBounds; simpa [B] using h
            have hsize:U64.size=B:=by norm_num [U64.size,U64.numBits,B]
            by_cases h0:x.val < y.val <;> by_cases h1:t0.val < p.2.2.val <;>
              simp only[h0,h1,if_true,if_false] at t0_post t1_post <;>
              obtain⟨e0,ho0⟩:=t0_post <;> obtain⟨e1,ho1⟩:=t1_post <;>
              (try rw[hsize] at e0) <;> (try rw[hsize] at e1) <;>
              (try rw[x_post] at e0) <;> (try rw[y_post] at e0) <;>
              rw[ho0,ho1] at ⊢ <;> simp at ⊢ <;> grind
          have hpow:B^(p.1.start.val+1)=B*B^p.1.start.val:=by
            rw[pow_succ]; ring
          rw[hpow];rw[result1_post]
          have hprod:t1.val*B^p.1.start.val + W b p.1.start.val*B^p.1.start.val + p.2.2.val*B^p.1.start.val = W a p.1.start.val*B^p.1.start.val + (if overflowing0 || overflowing1 then B else 0) * B^p.1.start.val:=by
            have h:=congrArg (·*B^p.1.start.val) ht1
            rwa [Nat.add_mul,Nat.add_mul,Nat.add_mul] at h
          by_cases hb:overflowing0 || overflowing1 <;> simp_all [hb] <;> linarith [hseg,hprod]
        · intro j hj
          by_cases hjj:j=p.1.start.val
          · subst hjj; omega
          · rw[result1_post1 j hjj];exact hzero j (by omega)
    · simp only[hlt,if_false] at ho
      obtain⟨rfl,hstart1⟩:=ho
      have hstart4:p.1.start.val=4:=by omega
      refine (WP.spec_ok _).mpr ?_;show V p.2.1=(V a+B^4-V b)%B^4
      have hV:V p.2.1=seg p.2.1 0 4:=a20 _
      have ha:V a=seg a 0 4:=a20 _
      have hb:V b=seg b 0 4:=a20 _
      rw[hstart4] at hseg;rw[hV,ha,hb]
      have hlt:=a18 p.2.1 0 4
      have hborrow:p.2.2.val=0∨p.2.2.val=1:=by omega
      rcases hborrow with hb0|hb0 <;> rw[hb0] at hseg
      · have he:seg a 0 4+B^4-seg b 0 4=seg p.2.1 0 4+B^4:=by
          omega
        rw[he,Nat.add_mod_right];exact (Nat.mod_eq_of_lt hlt).symm
      · have he:seg a 0 4+B^4-seg b 0 4=seg p.2.1 0 4:=by
          have h2:(1+1)*B^4=B^4+B^4:=by ring
          omega
        rw[he];exact (Nat.mod_eq_of_lt hlt).symm
  · refine⟨by simp,by simp,by simp,by simp[seg],?_⟩;intro j hj
    by_cases hj4:j < 4
    · have hjj:j=0∨j=1∨j=2∨j=3:=by omega
      rcases hjj with rfl|rfl|rfl|rfl <;>
        simp[result_post,result_post1,result_post2,result_post3]
    · show W result j=0;simp[W,a7 result,hj4]
theorem a79 (x:U256) (i:Nat) (hi:i < 4) :
    V x=seg x 0 i+W x i*B^i +
      B^(i+1)*seg x (i+1) (4-(i+1)):=by
  have h1:V x=seg x 0 i+B^i*seg x i (4-i):=by
    rw[a20]
    have e:(4:Nat)=i+(4-i):=by omega
    conv_lhs => rw[e]
    rw[a19]; simp
  have h2:seg x i (4-i)=W x i+B*seg x (i+1) (4-(i+1)):=by
    have e:4-i=(4-(i+1))+1:=by omega
    conv_lhs => rw[e]
    exact a23 x i (4-(i+1))
  rw[h1,h2,pow_succ];ring
theorem a80 {a b:U256} {i:Nat} (hi:i < 4)
    (hhi:∀ j, i < j → j < 4 → W a j=W b j) (hlt:W a i < W b i) :
    V a < V b:=by
  rw[a79 a i hi,a79 b i hi]
  have hseg:seg a (i+1) (4-(i+1))=seg b (i+1) (4-(i+1)):=by
    apply a21;intro t ht;apply hhi <;> omega
  rw[hseg]
  have ha:=a18 a 0 i
  have hb:=a18 b 0 i
  have e1:(W a i+1)*B^i=W a i*B^i+B^i:=by ring
  have e2:W a i+1 ≤ W b i:=hlt
  have e3:(W a i+1)*B^i ≤ W b i*B^i :=
    Nat.mul_le_mul_right _ e2
  omega
theorem a81 (x:U256) :
    is_zero x ⦃ b => (b=true↔V x=0) ⦄:=by
  unfold is_zero is_zero_loop
    NUM_WORDS
  apply loop.spec_decr_nat
    (measure:=fun it:core.ops.range.Range Usize => 4-it.start.val)
    (inv:=fun it:core.ops.range.Range Usize =>
      it.end.val=4∧it.start.val≤4 ∧
      ∀ i, i < it.start.val → W x i=0)
  · intro it hinv
    obtain⟨hend,hstart,hzero⟩:=hinv
    unfold is_zero_loop.body;apply WP.spec_bind (core.iter.range.IteratorRange.next_Usize_spec it)
    rintro ⟨o,iter1⟩ ⟨ho,hend1⟩
    by_cases hlt:it.start.val < it.end.val
    · simp only[hlt,if_true] at ho
      obtain⟨rfl,hstart1⟩:=ho
      step*
      · have hw:W x it.start.val≠0:=by
          have h1:W x it.start.val=i1.val:=by
            simp[W,i1_post,show it.start.val < 4 by omega]
          rw[h1]; simp_all
        constructor
        · intro hb; simp at hb
        · intro hV;exfalso
          have h:=a79 x it.start.val (by omega)
          have e:1*B^it.start.val ≤ W x it.start.val*B^it.start.val := Nat.mul_le_mul_right _ (by omega)
          have hpow:0 < B^it.start.val:=Nat.pow_pos a22
          omega
      · refine⟨by rw[hend1]; exact hend,by omega,?_,by omega⟩;intro i hi
        by_cases hii:i=it.start.val
        · subst hii
          have h1:W x it.start.val=i1.val:=by
            simp[W,i1_post,show it.start.val < 4 by omega]
          rw[h1]; simp_all
        · exact hzero i (by omega)
    · simp only[hlt,if_false] at ho
      obtain⟨rfl,hstart1⟩:=ho
      refine (WP.spec_ok _).mpr ?_;constructor
      · intro _;exact a28 (fun i hi => hzero i (by omega))
      · intro _; rfl
  · refine⟨by simp,by simp,?_⟩;intro i hi; simp at hi
theorem a82 (a b:U256) :
    lte a b ⦃ r => (r=true↔V a ≤ V b) ⦄:=by
  unfold lte lte_loop
  have _:=@a30
  step*;apply loop.spec_decr_nat
    (measure:=fun it:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      it.iter.end.val)
    (inv:=fun it:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) =>
      it.iter.start.val=0∧it.iter.end.val≤4 ∧
      ∀ j, it.iter.end.val ≤ j → j < 4 → W a j=W b j)
  · intro it hinv
    obtain⟨hstart,hend,heq⟩:=hinv
    unfold lte_loop.body;apply WP.spec_bind (a30 it)
    rintro ⟨o,iter1⟩ ho
    by_cases hlt:it.iter.start.val < it.iter.end.val
    · simp only[hlt,if_true] at ho
      obtain⟨i,rfl,hi,hstart1,hend1⟩:=ho
      step*
      have hWa:i1.val=W a i.val:=by
        simp[W,i1_post,show i.val < 4 by omega]
      have hWb:i2.val=W b i.val:=by
        simp[W,i2_post,show i.val < 4 by omega]
      by_cases hlt2:W a i.val < W b i.val
      · have hc:core.cmp.impls.OrdU64.cmp i1 i2=Ordering.lt:=by
          simp[hWa,hWb,Nat.compare_eq_lt,hlt2]
        simp only[hc,lift,bind_ok];refine (WP.spec_ok _).mpr ?_;constructor
        · intro _
          have h:=a80 (show i.val < 4 by omega)
            (fun j hj1 hj2 => heq j (by omega) hj2) hlt2
          omega
        · intro _; rfl
      · by_cases heq2:W a i.val=W b i.val
        · have hc:core.cmp.impls.OrdU64.cmp i1 i2=Ordering.eq:=by
            simp[hWa,hWb,heq2]
          simp only[hc,lift,bind_ok];refine (WP.spec_ok _).mpr ?_;refine⟨by simp[hstart1,hstart],by omega,?_,by omega⟩;intro j hj1 hj2
          by_cases hji:j=i.val
          · subst hji; exact heq2
          · exact heq j (by omega) hj2
        · have hgt2:W b i.val < W a i.val:=by omega
          have hc:core.cmp.impls.OrdU64.cmp i1 i2=Ordering.gt:=by
            simp[hWa,hWb,Nat.compare_eq_gt,hgt2]
          simp only[hc,lift,bind_ok];refine (WP.spec_ok _).mpr ?_;constructor
          · intro hb; simp at hb
          · intro hle;exfalso
            have h:=a80 (a:=b) (b:=a) (show i.val < 4 by omega)
              (fun j hj1 hj2 => (heq j (by omega) hj2).symm) hgt2
            omega
    · simp only[hlt,if_false] at ho
      obtain⟨rfl,rfl⟩:=ho
      refine (WP.spec_ok _).mpr ?_;constructor
      · intro _
        have hve:V a=V b:=by
          rw[V_eq,V_eq,heq 0 (by omega) (by norm_num), heq 1 (by omega) (by norm_num),heq 2 (by omega) (by norm_num), heq 3 (by omega) (by norm_num)]
        omega
      · intro _; rfl
  · refine⟨?_,?_,?_⟩ <;> simp_all [a7]
theorem a83 (x:U256)
    (iter:core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (res:U256) (hstart:iter.iter.start.val=0)
    (hend:iter.iter.end.val≤3)
    (hzero:∀ j, j ≤ iter.iter.end.val → W res j=0)
    (hdone:∀ i, iter.iter.end.val ≤ i → i < 3 → W res (i+1)=W x i) :
    shift_word_left_loop iter x res
      ⦃ y => W y 0=0∧∀ i, i < 3 → W y (i+1)=W x i ⦄:=by
  unfold shift_word_left_loop;apply loop.spec_decr_nat
    (measure:=fun p:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.end.val)
    (inv:=fun p:core.iter.adapters.rev.Rev (core.ops.range.Range Usize) × U256 =>
      p.1.iter.start.val=0∧p.1.iter.end.val≤3 ∧
      (∀ j, j ≤ p.1.iter.end.val → W p.2 j=0) ∧
      ∀ i, p.1.iter.end.val ≤ i → i < 3 → W p.2 (i+1)=W x i)
  · rintro ⟨it,res1⟩ ⟨hstart,hend,hzero,hdone⟩;dsimp only at hstart hend hzero hdone;unfold shift_word_left_loop.body;apply WP.spec_bind (a30 it);rintro ⟨o,iter1⟩ ho
    by_cases hlt:it.iter.start.val < it.iter.end.val
    · simp only[hlt,if_true] at ho
      obtain⟨i,rfl,hi,hstart1,hend1⟩:=ho
      step*
      have hW:∀ j, W { items:=a } j = if j=i.val+1 then W x i.val else W res1 j:=by
        intro j
        by_cases hj:j=i.val+1
        · rw[if_pos hj];simp[W,a_post,i1_post,i2_post,List.getElem?_set,a7 res1,a7 x,hj, show i.val < 4 by omega,show i.val+1 < 4 by omega,show j < 4 by omega]
        · rw[if_neg hj];simp[W,a_post,i2_post,a7 res1,hj]
      refine⟨by simp[hstart1,hstart],by omega,?_,?_,by omega⟩
      · intro j hj;rw[hW j,if_neg (by omega)];exact hzero j (by omega)
      · intro k hk1 hk2;rw[hW (k+1)]
        by_cases hk:k=i.val
        · subst hk; rw[if_pos rfl]
        · rw[if_neg (by omega)];exact hdone k (by omega) hk2
    · simp only[hlt,if_false] at ho
      obtain⟨rfl,rfl⟩:=ho
      refine (WP.spec_ok _).mpr ?_;refine⟨hzero 0 (by omega),fun i hi => hdone i (by omega) hi⟩
  · exact⟨hstart,hend,hzero,hdone⟩
theorem a84 (x:U256) :
    shift_word_left x ⦃ y =>
      W y 0=0∧(∀ i, i < 3 → W y (i+1)=W x i) ∧
      V y=(V x*B)%B^4 ⦄:=by
  unfold shift_word_left NUM_WORDS
  have _:=@a50
  have _:=@a30
  step*
  have hloop:=a83 x iter result (by simp[iter_post])
    (by simp[iter_post,i_post]) (by
      intro j hj;simp[iter_post,i_post] at hj
      have hjj:j=0∨j=1∨j=2∨j=3:=by omega
      rcases hjj with rfl|rfl|rfl|rfl <;>
        simp[result_post,result_post1,result_post2,result_post3])
    (by intro i hi1 hi2; simp[iter_post,i_post] at hi1; omega)
  refine WP.spec_mono hloop ?_;intro y hy;refine⟨hy.1,hy.2,?_⟩
  have hy1:W y 1=W x 0:=hy.2 0 (by norm_num)
  have hy2:W y 2=W x 1:=hy.2 1 (by norm_num)
  have hy3:W y 3=W x 2:=hy.2 2 (by norm_num)
  have he:V x*B=V y+W x 3*B^4:=by
    rw[V_eq,V_eq,hy.1,hy1,hy2,hy3]; ring
  rw[he,Nat.add_comm (V y) (W x 3*B^4),Nat.mul_comm (W x 3) (B^4),Nat.mul_add_mod];exact (Nat.mod_eq_of_lt (V_lt y)).symm
theorem a85 (x:U256) :
    checked_shift_word_left x ⦃ r =>
      match r with
      | some y => W x 3=0∧V y=V x*B
      | none => W x 3≠0 ⦄:=by
  unfold checked_shift_word_left
  have _:=@a84
  step*
  obtain⟨a,b,c,d,hx⟩:=a8 x
  have hlast:core.slice.Slice.last s=Result.ok (some d):=by
    simp[core.slice.Slice.last,s_post,hx]
  have hd:W x 3=d.val:=by simp[W,hx]
  rw[hlast];step*
  have hw3:W x 3=0:=by rw[hd]; simp_all
  refine⟨hw3,?_⟩;rw[um_post2]
  have hlt:V x < B^3 :=
    a26 (by norm_num) (fun i hi1 hi2 => by
      have hii:i=3:=by omega
      subst hii; exact hw3)
  have hlt2:V x*B < B^4:=by
    have h:=Nat.mul_lt_mul_of_lt_of_le hlt (le_refl B) a22
    have e:B^3*B=B^4:=by ring
    omega
  exact Nat.mod_eq_of_lt hlt2
theorem a86:U128.max=B*B-1:=by
  simp[U128.max,Std.UScalar.max,U128.numBits,B]
theorem a87 {z:U128} {w:U128} (h:w.val=z.val%B):w.val < B:=by
  rw[h]; exact Nat.mod_lt _ a22
theorem a88 {z:U128} {w:U128} (h:w.val=z.val/B):w.val < B:=by
  rw[h]
  have hb:=z.hBounds
  simp[B] at hb ⊢;exact Nat.div_lt_of_lt_mul (by
    have e:(2:ℕ)^64*2^64=2^128:=by norm_num
    omega)
theorem a89 {b:Nat} (hb:2 ≤ b):(b-1)*(b-1)+2*b ≤ b*b+1:=by
  cases b with
  | zero => omega
  | succ n => simp[Nat.succ_mul,Nat.mul_succ]; nlinarith
theorem a90 {a b:Nat} (ha:a < B) (hb:b < B) :
    a*b ≤ U128.max:=by
  rw[a86]
  have h:=Nat.mul_le_mul (show a ≤ B-1 by omega) (show b ≤ B-1 by omega)
  have e:=a89 B_ge
  omega
theorem a91 {b v0 v1 n0 n1 c0 a1 b0 c1 lc0 hc0v la1 ha1v lb0 hb0v lc1 hc1v:Nat}
    (hc0:c0=lc0+b*hc0v) (ha1:a1=la1+b*ha1v)
    (hb0:b0=lb0+b*hb0v) (hc1:c1=lc1+b*hc1v)
    (e1:c0=v0*n0) (e2:a1=v0*n1) (e3:b0=v1*n0)
    (e4:c1=hc0v+la1+lb0) :
    (lc1*b+lc0)+b^2*(v1*n1+hc1v+ha1v+hb0v) =
      (v0+b*v1)*(n0+b*n1):=by
  nlinarith [hc0,ha1,hb0,hc1,e1,e2,e3,e4]
theorem a92 {a b c:Nat} (ha:a ≤ c) (hb:b ≤ B-1)
    (hc:c+(B-1) ≤ B*B-1):a+b ≤ U128.max:=by
  rw[a86]; omega
theorem a93 {b c:Nat} (hb:4 ≤ b) (hc:c≤(b-1)*(b-1)+2) :
    c+(b-1) ≤ b*b-1:=by
  cases b with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n => simp[Nat.succ_mul,Nat.mul_succ] at hc ⊢; nlinarith [hc]
theorem a94 {b c:Nat} (hb:4 ≤ b) (hc:c≤2*b) :
    c+(b-1) ≤ b*b-1:=by
  apply a93 hb
  cases b with
  | zero => omega
  | succ n =>
    cases n with
    | zero => omega
    | succ n =>
      cases n with
      | zero => omega
      | succ n =>
        cases n with
        | zero => omega
        | succ n => simp[Nat.succ_mul,Nat.mul_succ] at hc ⊢; nlinarith [hc]
theorem a95 (v n:U128) :
    mul_u256 v n ⦃ y => V y=v.val*n.val ⦄:=by
  unfold mul_u256
  have _:=@a39
  have _:=@a40
  have _:=@a41
  have _:=@a42
  have _:=@a44
  have _:=@a50
  step*
  · exact a90 (a87 i_post) (a87 i1_post)
  · exact a90 (a87 i_post) (a88 i2_post)
  · exact a90 (a88 i3_post) (a87 i1_post)
  · have h4:i4.val < B:=a88 i4_post
    have h5:i5.val < B:=a87 i5_post
    apply a92 (c:=B-1) (by omega) (by omega);exact a94 (by unfold B; norm_num) (by omega)
  · have h4:i4.val < B:=a88 i4_post
    have h5:i5.val < B:=a87 i5_post
    have h7:i7.val < B:=a87 i7_post
    apply a92 (c:=2*B-2) (by rw[i6_post]; omega) (by omega);exact a94 (by unfold B; norm_num) (by omega)
  · exact a90 (a88 i3_post) (a88 i2_post)
  · have h10:i10.val≤(B-1)*(B-1):=by
      rw[i10_post];exact Nat.mul_le_mul (by have:=a88 i3_post; omega)
        (by have:=a88 i2_post; omega)
    have h11:i11.val≤2:=by
      rw[i11_post]
      have h4:i4.val < B:=a88 i4_post
      have h5:i5.val < B:=a87 i5_post
      have h7:i7.val < B:=a87 i7_post
      have hc1:c1.val < 3*B:=by rw[c1_post,i6_post]; omega
      have hlt:c1.val/B < 3 := (Nat.div_lt_iff_lt_mul a22).mpr hc1
      omega
    have hB3:3 ≤ B:=by norm_num [B]
    apply a92 (c:=(B-1)*(B-1)) h10 (by omega);exact a93 (by unfold B; norm_num) (Nat.le_add_right _ _)
  · have h10:i10.val≤(B-1)*(B-1):=by
      rw[i10_post];exact Nat.mul_le_mul (by have:=a88 i3_post; omega)
        (by have:=a88 i2_post; omega)
    have h11:i11.val≤2:=by
      rw[i11_post]
      have h4:i4.val < B:=a88 i4_post
      have h5:i5.val < B:=a87 i5_post
      have h7:i7.val < B:=a87 i7_post
      have hc1:c1.val < 3*B:=by rw[c1_post,i6_post]; omega
      have hlt:c1.val/B < 3 := (Nat.div_lt_iff_lt_mul a22).mpr hc1
      omega
    have h13:i13.val < B:=a88 i13_post
    apply a92 (c:=(B-1)*(B-1)+2) (by rw[i12_post]; omega) (by omega);exact a93 (by unfold B; norm_num) (by omega)
  ·
    have hv:v.val=i.val+B*i3.val:=by
      rw[i_post,i3_post]
      have h:=Nat.mod_add_div v.val B; omega
    have hn:n.val=i1.val+B*i2.val:=by
      rw[i1_post,i2_post]
      have h:=Nat.mod_add_div n.val B; omega
    have hc0:c0.val=i9.val+B*i4.val:=by
      rw[i9_post,i4_post]
      have h:=Nat.mod_add_div c0.val B; omega
    have ha1:a1.val=i5.val+B*i13.val:=by
      rw[i5_post,i13_post]
      have h:=Nat.mod_add_div a1.val B; omega
    have hb0:b0.val=i7.val+B*i15.val:=by
      rw[i7_post,i15_post]
      have h:=Nat.mod_add_div b0.val B; omega
    have hc1:c1.val=i8.val+B*i11.val:=by
      rw[i8_post,i11_post]
      have h:=Nat.mod_add_div c1.val B; omega
    have e1:c0.val=i.val*i1.val:=c0_post
    have e2:a1.val=i.val*i2.val:=a1_post
    have e3:b0.val=i3.val*i1.val:=b0_post
    have e4:c1.val=i4.val+i5.val+i7.val:=by rw[c1_post,i6_post]
    have hvn:v.val*n.val < B^4:=by
      have hvb:v.val < B*B:=by
        have h:=v.hBounds; simp[B] at h ⊢; omega
      have hnb:n.val < B*B:=by
        have h:=n.hBounds; simp[B] at h ⊢; omega
      have h:=Nat.mul_lt_mul_of_lt_of_le hvb (le_of_lt hnb) (Nat.mul_pos a22 a22)
      have e:B*B*(B*B)=B^4:=by ring
      omega
    have e5:i14.val=i3.val*i2.val+i11.val+i13.val:=by
      rw[i14_post,i12_post,i10_post]
    have hkey:c01.val+B^2*(i14.val+i15.val)=v.val*n.val:=by
      rw[c01_post,hv,hn,e5]
      have h:=a91 hc0 ha1 hb0 hc1 e1 e2 e3 e4
      convert h using 1 <;> ring
    rw[a86]
    have hB2:0 < B^2:=Nat.pow_pos a22
    have hlt:B^2*(i14.val+i15.val) < B^4:=by omega
    have e:B^4=B^2*(B*B):=by ring
    have hlt2:i14.val+i15.val < B*B :=
      Nat.lt_of_mul_lt_mul_left (by omega:B^2*(i14.val+i15.val) < B^2*(B*B))
    omega
  · have hv:v.val=i.val+B*i3.val:=by
      rw[i_post,i3_post]
      have h:=Nat.mod_add_div v.val B; omega
    have hn:n.val=i1.val+B*i2.val:=by
      rw[i1_post,i2_post]
      have h:=Nat.mod_add_div n.val B; omega
    have hc0:c0.val=i9.val+B*i4.val:=by
      rw[i9_post,i4_post]
      have h:=Nat.mod_add_div c0.val B; omega
    have ha1:a1.val=i5.val+B*i13.val:=by
      rw[i5_post,i13_post]
      have h:=Nat.mod_add_div a1.val B; omega
    have hb0:b0.val=i7.val+B*i15.val:=by
      rw[i7_post,i15_post]
      have h:=Nat.mod_add_div b0.val B; omega
    have hc1:c1.val=i8.val+B*i11.val:=by
      rw[i8_post,i11_post]
      have h:=Nat.mod_add_div c1.val B; omega
    rw[y_post4,c01_post,hv,hn]
    have e1:c0.val=i.val*i1.val:=c0_post
    have e2:a1.val=i.val*i2.val:=a1_post
    have e3:b0.val=i3.val*i1.val:=b0_post
    have e4:c1.val=i4.val+i5.val+i7.val:=by rw[c1_post,i6_post]
    have e5:c11.val=i3.val*i2.val+i11.val+i13.val+i15.val:=by
      rw[c11_post,i14_post,i12_post,i10_post]
    rw[e5]
    have h:=a91 hc0 ha1 hb0 hc1 e1 e2 e3 e4
    convert h using 1 <;> ring
def a96 (round_up:Bool) (num den q:Nat):Prop :=
  if round_up then num ≤ q*den∧(q=0∨(q-1)*den < num)
  else q*den ≤ num∧num < (q+1)*den
theorem a97 {num den:Nat} (hden:0 < den) :
    a96 false num den (num/den):=by
  unfold a96;simp only[Bool.false_eq_true,if_false];constructor
  · exact Nat.div_mul_le_self num den
  · have h:=Nat.div_add_mod num den
    have hm:=Nat.mod_lt num hden
    have e:(num/den+1)*den=den*(num/den)+den:=by ring
    omega
theorem a98 {num den:Nat} (hden:0 < den) :
    a96 true num den (if num%den=0 then num/den else num/den+1):=by
  unfold a96;simp only[if_true]
  have h:=Nat.div_add_mod num den
  have hm:=Nat.mod_lt num hden
  have hcomm:(num/den)*den=den*(num/den):=Nat.mul_comm _ _
  by_cases hr0:num%den=0
  · rw[if_pos hr0];constructor
    · omega
    · by_cases hq0:num/den=0
      · exact Or.inl hq0
      · right
        have e:(num/den-1)*den+den=(num/den)*den:=by
          cases h2:num/den with
          | zero => omega
          | succ n => simp[Nat.succ_mul]
        omega
  · rw[if_neg hr0];constructor
    · have e:(num/den+1)*den=den*(num/den)+den:=by ring
      omega
    · right;simp only[Nat.add_sub_cancel];omega
theorem a99 (n0 n1 d:U128) (round_up:Bool) :
    checked_mul_div_round_up_if n0 n1 d round_up ⦃ r =>
      match r with
      | core.result.Result.Ok u => a96 round_up (n0.val*n1.val) d.val u.val
      | core.result.Result.Err _ => d.val=0∨B*B ≤ n0.val*n1.val ⦄:=by
  unfold checked_mul_div_round_up_if;step*
  cases o with
  | none =>
    simp only[ok_or,branch,
      from_residual,
      FromSame.from,bind_ok]
    step*;refine Or.inr ?_
    have hmax:U128.max=B*B-1:=a86
    omega
  | some val =>
    simp only[ok_or,branch,bind_ok];step*
    all_goals
      have hdpos:0 < d.val:=by
        have hd:d.val≠0:=by simp_all
        omega
      have hdm:=Nat.div_add_mod (n0.val*n1.val) d.val
      dsimp only at o_post
      have hval:val.val=n0.val*n1.val:=o_post.2.1
      have hdiv:val.val/d.val=(n0.val*n1.val)/d.val:=by rw[hval]
      have hmod:val.val%d.val=(n0.val*n1.val)%d.val:=by rw[hval]
    · have hrem:0 < n0.val*n1.val%d.val:=by simp_all [hmod]
      have h1val:(1#u128).val=1:=rfl
      have hprod:n0.val*n1.val ≤ U128.max:=o_post.1
      have h1:(n0.val*n1.val)/d.val ≤ d.val*((n0.val*n1.val)/d.val) := Nat.le_mul_of_pos_left _ hdpos
      omega
    · have hrem:0 < n0.val*n1.val%d.val:=by simp_all [hmod]
      have h:=a98 (num:=n0.val*n1.val) (den:=d.val) hdpos
      rw[if_neg (by omega:¬ n0.val*n1.val%d.val=0)] at h;rw[n2_post,n_post,hdiv]; exact h
    · have h:=a98 (num:=n0.val*n1.val) (den:=d.val) hdpos;rw[if_pos (by simp_all:n0.val*n1.val%d.val=0)] at h;rw[n_post,hdiv]; exact h
    · have h:=a97 (num:=n0.val*n1.val) (den:=d.val) hdpos;rw[n_post,hdiv]; exact h
theorem a100 (n0 n1 d:U128) :
    checked_mul_div n0 n1 d ⦃ r =>
      match r with
      | core.result.Result.Ok u => a96 false (n0.val*n1.val) d.val u.val
      | core.result.Result.Err _ => d.val=0∨B*B ≤ n0.val*n1.val ⦄:=by
  unfold checked_mul_div;exact a99 n0 n1 d false
theorem a101 (n0 n1 d:U128) :
    checked_mul_div_round_up n0 n1 d ⦃ r =>
      match r with
      | core.result.Result.Ok u => a96 true (n0.val*n1.val) d.val u.val
      | core.result.Result.Err _ => d.val=0∨B*B ≤ n0.val*n1.val ⦄:=by
  unfold checked_mul_div_round_up;exact a99 n0 n1 d true
theorem a102 (n d:U128) (round_up:Bool) :
    div_round_up_if n d round_up ⦃ r =>
      match r with
      | core.result.Result.Ok u => a96 round_up n.val d.val u.val∧0 < d.val
      | core.result.Result.Err _ => d.val=0 ⦄:=by
  unfold div_round_up_if;step*
  all_goals
    have hdpos:0 < d.val:=by
      have hd:d.val≠0:=by simp_all
      omega
    have hdm:=Nat.div_add_mod n.val d.val
  · have hrem:0 < n.val%d.val:=by simp_all
    have h1val:(1#u128).val=1:=rfl
    have hmax:U128.max=B*B-1:=a86
    have hn:=n.hBounds
    simp[B] at hn hmax
    have h1:n.val/d.val ≤ d.val*(n.val/d.val) :=
      Nat.le_mul_of_pos_left _ hdpos
    omega
  · have hrem:0 < n.val%d.val:=by simp_all
    have h:=a98 (num:=n.val) (den:=d.val) hdpos
    rw[if_neg (by omega:¬ n.val%d.val=0)] at h;rw[q1_post,q_post]; exact⟨h,hdpos⟩
  · have h:=a98 (num:=n.val) (den:=d.val) hdpos;rw[if_pos (by simp_all:n.val%d.val=0)] at h;rw[q_post]; exact⟨h,hdpos⟩
  · have h:=a97 (num:=n.val) (den:=d.val) hdpos;rw[q_post]; exact⟨h,hdpos⟩
theorem a103 {n d q r:U256} {b:Bool}
    (h:U256Muldiv.div n d b=Result.ok (q,r)) :
    0 < V d:=by
  unfold U256Muldiv.div at h
  obtain⟨dividend,-,h1⟩:=a9 h
  obtain⟨quotient,-,h2⟩:=a9 h1
  obtain⟨ndUs,-,h3⟩:=a9 h2
  obtain⟨nvUs,hnv,h4⟩:=a9 h3
  obtain⟨u,hu,-⟩:=a9 h4
  have hpost:=a10 (a53 d) hnv
  have hne:nvUs.val≠0:=by
    intro hc
    have hcond:nvUs=0#usize:=by
      apply Std.UScalar.eq_of_val_eq; simp[hc]
    simp only[Std.massert,hcond] at hu;simp at hu
  rcases hpost.2.2.1 with hh|hh
  · omega
  · have hpow:0 < B^(nvUs.val-1):=Nat.pow_pos a22;omega
theorem a104 {n d:U256} {round_up:Bool} {r}
    (h:div_round_up_if_u256 n d round_up=Result.ok r) :
    match r with
    | core.result.Result.Ok u => a96 round_up (V n) (V d) u.val
    | core.result.Result.Err _ =>
        B^2 ≤ V n/V d+(if round_up∧V n%V d≠0 then 1 else 0):=by
  unfold div_round_up_if_u256 at h
  obtain⟨⟨q,rem⟩,hdiv,hrest⟩:=a9 h
  have hdpos:0 < V d:=a103 hdiv
  have hqr:=a76 n d q rem round_up hdiv
  obtain⟨result,hresult,htry⟩:=a9 hrest
  have htry_post:=a10 (a54 result) htry
  have hVresult:V result =
      V n/V d+(if round_up∧V n%V d≠0 then 1 else 0):=by
    cases round_up with
    | false =>
      simp only[Bool.false_eq_true,if_false] at hresult
      have:result=q:=a11 hresult.symm
      subst this;simp[hqr.1]
    | true =>
      simp only[if_true] at hresult
      obtain⟨b,hb,hrest2⟩:=a9 hresult
      have hbpost:=a10 (a81 rem) hb
      cases b with
      | true =>
        simp only[if_true] at hrest2
        have hres:result=q:=a11 hrest2.symm
        subst hres
        have hrem0:V n%V d=0:=by
          have h1:V rem=0:=hbpost.mp rfl
          rw[hqr.2] at h1;simpa using h1
        simp[hqr.1,hrem0]
      | false =>
        simp only[Bool.false_eq_true,if_false] at hrest2
        obtain⟨um,hum,hadd⟩:=a9 hrest2
        have humpost:=a10 (a50 0#u128 1#u128) hum
        have hVum:V um=1:=by
          rw[humpost.2.2.2.2]; simp[B]
        have haddpost:=a10 (a77 q um) hadd
        have hremne:V n%V d≠0:=by
          intro hc
          have h1:V rem=0:=by rw[hqr.2]; simp[hc]
          have h2:(false:Bool)=true:=hbpost.mpr h1
          simp at h2
        have hq1:V q+1 < B^4:=by
          have hVn:=V_lt n
          have hdm:=Nat.div_add_mod (V n) (V d)
          have hq:V q=V n/V d:=hqr.1
          by_cases hd2:2 ≤ V d
          · have hle:V n/V d ≤ V n/2:=Nat.div_le_div_left hd2 (by norm_num)
            have hB:2 < B^4:=by
              have:(2:Nat) < B:=by unfold B; norm_num
              calc (2:Nat) < B:=this
              _ ≤ B^4:=Nat.le_self_pow (by norm_num) B
            omega
          · have hd1:V d=1:=by omega
            rw[hd1,Nat.mod_one] at hremne;exact absurd rfl hremne
        rw[haddpost,hVum,hqr.1]
        have hmod:(V n/V d+1)%B^4=V n/V d+1 := Nat.mod_eq_of_lt (by rw[← hqr.1]; exact hq1)
        rw[hmod];simp[hremne]
  cases r with
  | Ok u =>
    simp only[] at htry_post ⊢
    have hu:u.val=V result:=htry_post
    rw[hu,hVresult]
    cases round_up with
    | false =>
      simp only[Bool.false_eq_true,false_and,if_false,Nat.add_zero];exact a97 hdpos
    | true =>
      by_cases hrem0:V n%V d=0
      · simp[hrem0]
        have h:=a98 (num:=V n) (den:=V d) hdpos
        rwa [if_pos hrem0] at h
      · simp[hrem0]
        have h:=a98 (num:=V n) (den:=V d) hdpos
        rwa [if_neg hrem0] at h
  | Err e =>
    simp only[] at htry_post ⊢;rw[hVresult] at htry_post;exact htry_post
def a105 (round_up:Bool) (num den:Nat)
    (r:core.result.Result AmountDeltaU64 ErrorCode):Prop :=
  match r with
  | core.result.Result.Ok (AmountDeltaU64.Valid v) =>
      a96 round_up num den v.val
  | core.result.Result.Ok (AmountDeltaU64.ExceedsMax _) =>
      (B-1)*den < num
  | core.result.Result.Err _ => True
theorem a106 (p0 p1:U128) :
    increasing_price_order p0 p1 ⦃ p =>
      p.1.val=min p0.val p1.val∧p.2.val=max p0.val p1.val ⦄:=by
  unfold increasing_price_order;step*
  all_goals simp_all [min_def,max_def] <;> omega
theorem a107 (round_up:Bool) (den:Nat) (hden:0 < den) :
    a96 round_up 0 den 0:=by
  cases round_up <;> simp[a96,hden]
theorem a108 (p0 p1 lq:U128) (round_up:Bool) :
    try_get_amount_delta_b p0 p1 lq round_up ⦃ r =>
      a105 round_up (lq.val*(max p0.val p1.val-min p0.val p1.val)) B r ⦄:=by
  unfold try_get_amount_delta_b
  have _:=@a106
  step*
  · rw[sqrt_price_lower_post,sqrt_price_lower_post1];omega
  · simp only[a105]
    have h0:(0#u128).val=0:=rfl
    rw[h0,Nat.zero_mul];exact a107 round_up B a22
  · simp only[a105]
    have hn1:max p0.val p1.val-min p0.val p1.val=0:=by
      have h1:n1.val=0:=by simp_all
      rw[n1_post,sqrt_price_lower_post,sqrt_price_lower_post1] at h1;exact h1
    rw[hn1,Nat.mul_zero];exact a107 round_up B a22
  · simp only[a105]
    have hnum:lq.val*n1.val =
        lq.val*(max p0.val p1.val-min p0.val p1.val):=by
      rw[n1_post,sqrt_price_lower_post,sqrt_price_lower_post1]
    have hmax:U128.max=B*B-1:=a86
    have he:(B-1)*B=B*B-B:=by rw[Nat.sub_mul,one_mul]
    rw[he]
    have hB:1 < B:=by unfold B; norm_num
    have hnone:U128.max < lq.val*n1.val:=by simp_all
    rw[hnum] at hnone;omega
  · simp[Q64_RESOLUTION]
  · cases round_up <;> simp only[Bool.false_eq_true,if_false,if_true] <;> step*
    all_goals
      have hnum:p.val=lq.val*(max p0.val p1.val-min p0.val p1.val):=by
        have h1:p.val=lq.val*n1.val:=by simp_all
        rw[n1_post,sqrt_price_lower_post,sqrt_price_lower_post1] at h1;exact h1
      have hple:p.val ≤ U128.max:=by simp_all
      have hmax128:U128.max=B*B-1:=a86
      have hi:i.val=p.val/B:=by
        rw[i_post];simp[Q64_RESOLUTION,B,Nat.shiftRight_eq_div_pow]
      have hdivlt:p.val/B < B:=by
        rw[Nat.div_lt_iff_lt_mul a22]
        have hBB:0 < B*B:=Nat.mul_pos a22 a22
        omega
      have hres:result.val=p.val/B:=by
        rw[result_post];simp only[UScalar.cast_val_eq]
        have h1:i.val%2^UScalarTy.U64.numBits=i.val:=by
          apply Nat.mod_eq_of_lt;rw[hi]
          have h2:(2:Nat)^UScalarTy.U64.numBits=B:=rfl
          rw[h2]; exact hdivlt
        rw[h1,hi]
    · simp only[a105];rw[hres,hnum];exact a97 a22
    · simp only[a105]
      have hx:x.val=p.val%B:=by
        rw[x_post];simp only[Q64_MASK]
        have h:=a38 p.val 64
        simp[B] at h ⊢;exact h
      have hxpos:0 < x.val:=by
        have h:decide (x > 0#u128)=true:=by assumption
        simp at h;exact h
      have hMAX:result.val=B-1:=by
        have h:result=core.num.U64.MAX:=by assumption
        rw[h]; rfl
      have hdm:=Nat.div_add_mod p.val B
      have hcomm:(B-1)*B=B*(B-1):=Nat.mul_comm _ _
      have hprod:B*(p.val/B)=B*(B-1):=by rw[← hres,hMAX]
      omega
    · have hmax64:U64.max=B-1:=by norm_num [U64.max,U64.numBits,B]
      have h1val:(1#u64).val=1:=rfl
      have hlt:result.val < B-1:=by
        have hb:=result.hBounds
        simp[B] at hb
        by_contra hc
        push_neg at hc
        have heq:result.val=B-1:=by omega
        have hne:result ≠ core.num.U64.MAX:=by assumption
        apply hne;apply Std.UScalar.eq_of_val_eq;rw[heq]; rfl
      omega
    · simp only[a105]
      have hx:x.val=p.val%B:=by
        rw[x_post];simp only[Q64_MASK]
        have h:=a38 p.val 64
        simp[B] at h ⊢;exact h
      have hxpos:0 < x.val:=by
        have h:decide (x > 0#u128)=true:=by assumption
        simp at h;exact h
      rw[result1_post,hres,hnum]
      have h:=a98
        (num:=lq.val*(max p0.val p1.val-min p0.val p1.val)) (den:=B) a22
      rw[if_neg (by rw[← hnum]; omega)] at h;exact h
    · simp only[a105]
      have hx:x.val=p.val%B:=by
        rw[x_post];simp only[Q64_MASK]
        have h:=a38 p.val 64
        simp[B] at h ⊢;exact h
      have hx0:x.val=0:=by
        have h:¬ decide (x > 0#u128)=true:=by assumption
        simp at h;omega
      rw[hres,hnum]
      have h:=a98
        (num:=lq.val*(max p0.val p1.val-min p0.val p1.val)) (den:=B) a22
      rw[if_pos (by rw[← hnum]; omega)] at h;exact h
theorem a109 {p0 p1 lq:U128} {round_up:Bool} {r}
    (h:try_get_amount_delta_a p0 p1 lq round_up =
      Result.ok r) :
    a105 round_up
      (lq.val*(max p0.val p1.val-min p0.val p1.val)*B)
      (max p0.val p1.val*min p0.val p1.val) r:=by
  unfold try_get_amount_delta_a at h
  obtain⟨⟨lo,hi⟩,hord,h1⟩:=a9 h
  have hord_post:=a10 (a106 p0 p1) hord
  dsimp only at hord_post
  obtain⟨hlo,hhi⟩:=hord_post
  obtain⟨diff,hdiff,h2⟩:=a9 h1
  have hdiff_post:diff.val=hi.val-lo.val:=by
    have hspec:(HSub.hSub hi lo) ⦃ z => z.val=hi.val-lo.val ⦄:=by
      step*;omega
    exact a10 (m:=HSub.hSub hi lo) (x:=diff) hspec hdiff
  obtain⟨um,hum,h3⟩:=a9 h2
  have hum_post:=a10 (a95 lq diff) hum
  obtain⟨o,ho,h4⟩:=a9 h3
  have ho_post:=a10 (a85 um) ho
  obtain⟨r1,hr1,h5⟩:=a9 h4
  obtain⟨cf,hcf,h6⟩:=a9 h5
  cases o with
  | none =>
    simp only[ok_or] at hr1
    have hr1_eq:r1=RE
        ErrorCode.MultiplicationOverflow:=(a11 hr1).symm
    subst hr1_eq;simp only[branch] at hcf
    have hcf_eq:cf=ControlFlow.Break
        (RE ErrorCode.MultiplicationOverflow) :=
      (a11 hcf).symm
    subst hcf_eq;simp only[from_residual,
      FromSame.from] at h6
    have hr_eq:r=RE
        ErrorCode.MultiplicationOverflow:=(a11 (by simpa using h6)).symm
    subst hr_eq
    trivial
  | some val =>
    simp only[ok_or] at hr1
    have hr1_eq:r1=RO val:=(a11 hr1).symm
    subst hr1_eq;simp only[branch] at hcf
    have hcf_eq:cf=ControlFlow.Continue val :=
      (a11 hcf).symm
    subst hcf_eq;dsimp only at ho_post
    have hVval:V val =
        lq.val*(max p0.val p1.val-min p0.val p1.val)*B:=by
      rw[ho_post.2,hum_post,hdiff_post,hlo,hhi]
    obtain⟨den,hden,h7⟩:=a9 h6
    have hden_post:=a10 (a95 hi lo) hden
    have hVden:V den=max p0.val p1.val*min p0.val p1.val:=by
      rw[hden_post,hlo,hhi]
    obtain⟨⟨q,rem⟩,hdiv,h8⟩:=a9 h7
    have hdpos:0 < V den:=a103 hdiv
    have hqr:=a76 val den q rem round_up hdiv
    obtain⟨result,hresult,h9⟩:=a9 h8
    have hresult_post :
        (∀ u, result=RO u → a96 round_up (V val) (V den) u.val) ∧
        (∀ e, result=RE e → B^2 ≤ V val/V den + (if round_up∧V val%V den≠0 then 1 else 0)):=by
      have htry_cases:∀ (x:U256) (hx:V x = V val/V den + (if round_up∧V val%V den≠0 then 1 else 0))
          (htry:x.try_into_u128=Result.ok result),
          (∀ u, result=RO u → a96 round_up (V val) (V den) u.val) ∧
          (∀ e, result=RE e → B^2 ≤ V val/V den + (if round_up∧V val%V den≠0 then 1 else 0)):=by
        intro x hx htry
        have hpost:=a10 (a54 x) htry
        constructor
        · intro u hu;subst hu;dsimp only at hpost;rw[hpost,hx]
          cases round_up with
          | false =>
            simp only[Bool.false_eq_true,false_and,if_false,Nat.add_zero];exact a97 hdpos
          | true =>
            by_cases hrem0:V val%V den=0
            · simp[hrem0]
              have h:=a98 (num:=V val) (den:=V den) hdpos
              rwa [if_pos hrem0] at h
            · simp[hrem0]
              have h:=a98 (num:=V val) (den:=V den) hdpos
              rwa [if_neg hrem0] at h
        · intro e he;subst he;dsimp only at hpost;rw[hx] at hpost;exact hpost
      cases round_up with
      | false =>
        simp only[Bool.false_eq_true,if_false] at hresult;apply htry_cases q _ hresult;simp[hqr.1]
      | true =>
        simp only[if_true] at hresult
        obtain⟨b,hb,hrest⟩:=a9 hresult
        have hbpost:=a10 (a81 rem) hb
        cases b with
        | true =>
          simp only[if_true] at hrest;apply htry_cases q _ hrest
          have hrem0:V val%V den=0:=by
            have h1:V rem=0:=hbpost.mp rfl
            rw[hqr.2] at h1;simpa using h1
          simp[hqr.1,hrem0]
        | false =>
          simp only[Bool.false_eq_true,if_false] at hrest
          obtain⟨um1,hum1,hrest2⟩:=a9 hrest
          obtain⟨um2,hum2,htry⟩:=a9 hrest2
          apply htry_cases um2 _ htry
          have humpost:=a10 (a50 0#u128 1#u128) hum1
          have hVum1:V um1=1:=by rw[humpost.2.2.2.2]; simp[B]
          have haddpost:=a10 (a77 q um1) hum2
          have hremne:V val%V den≠0:=by
            intro hc
            have h1:V rem=0:=by rw[hqr.2]; simp[hc]
            have h2:(false:Bool)=true:=hbpost.mpr h1
            simp at h2
          have hq1:V q+1 < B^4:=by
            have hVn:=V_lt val
            by_cases hd2:2 ≤ V den
            · have hle:V val/V den ≤ V val/2 := Nat.div_le_div_left hd2 (by norm_num)
              have hB:2 < B^4:=by
                have h2:(2:Nat) < B:=by unfold B; norm_num
                calc (2:Nat) < B:=h2
                _ ≤ B^4:=Nat.le_self_pow (by norm_num) B
              omega
            · have hd1:V den=1:=by omega
              rw[hd1,Nat.mod_one] at hremne;exact absurd rfl hremne
          rw[haddpost,hVum1,hqr.1]
          have hmod:(V val/V den+1)%B^4=V val/V den+1 := Nat.mod_eq_of_lt (by rw[← hqr.1]; exact hq1)
          rw[hmod];simp[hremne]
    cases result with
    | Err err =>
      dsimp only at h9
      have hr_eq:r=RO
          (AmountDeltaU64.ExceedsMax err):=(a11 h9).symm
      subst hr_eq;simp only[a105]
      have hdenpos:0 < max p0.val p1.val*min p0.val p1.val:=by
        rw[← hVden]; exact hdpos
      have hdm:=Nat.div_add_mod
        (lq.val*(max p0.val p1.val-min p0.val p1.val)*B)
        (max p0.val p1.val*min p0.val p1.val)
      have hm:=Nat.mod_lt
        (lq.val*(max p0.val p1.val-min p0.val p1.val)*B) hdenpos
      have hB:2 ≤ B:=B_ge
      have hprod:(B-1)*(max p0.val p1.val*min p0.val p1.val) < (B^2-1)*(max p0.val p1.val*min p0.val p1.val) := (Nat.mul_lt_mul_right hdenpos).mpr
          (by have hBB:B < B^2:=by
                have h2:(2:Nat) ≤ B:=B_ge
                nlinarith [h2]
              omega)
      have hprod2:(B^2-1)*(max p0.val p1.val*min p0.val p1.val) = (max p0.val p1.val*min p0.val p1.val)*(B^2-1) := Nat.mul_comm _ _
      have hbig:=hresult_post.2 err rfl
      rw[hVval,hVden] at hbig
      by_cases hru:round_up ∧ lq.val*(max p0.val p1.val-min p0.val p1.val)*B % (max p0.val p1.val*min p0.val p1.val)≠0
      · rw[if_pos hru] at hbig
        have hmul:(max p0.val p1.val*min p0.val p1.val)*(B^2-1) ≤ (max p0.val p1.val*min p0.val p1.val) * (lq.val*(max p0.val p1.val-min p0.val p1.val)*B / (max p0.val p1.val*min p0.val p1.val)) := Nat.mul_le_mul_left _ (by have hB2:0 < B^2:=Nat.pow_pos a22; omega)
        omega
      · rw[if_neg hru] at hbig
        have hmul:(max p0.val p1.val*min p0.val p1.val)*(B^2-1) ≤ (max p0.val p1.val*min p0.val p1.val) * (lq.val*(max p0.val p1.val-min p0.val p1.val)*B / (max p0.val p1.val*min p0.val p1.val)) := Nat.mul_le_mul_left _ (by have hB2:0 < B^2:=Nat.pow_pos a22; omega)
        omega
    | Ok result1 =>
      dsimp only at h9
      obtain⟨i,hi_cast,h10⟩:=a9 h9
      have hi_val:i.val=B-1:=by
        have hspec:(lift (UScalar.cast .U128 core.num.U64.MAX) :
            Result U128) ⦃ z => z.val=B-1 ⦄:=by
          step*;simp_all [B,UScalar.cast_val_eq]
          decide
        exact a10 (m:=lift (UScalar.cast .U128 core.num.U64.MAX))
          (x:=i) hspec hi_cast
      by_cases hgt:result1 > i
      · rw[if_pos hgt] at h10
        have hr_eq:r=RO
            (AmountDeltaU64.ExceedsMax
              ErrorCode.TokenMaxExceeded):=(a11 h10).symm
        subst hr_eq;simp only[a105]
        have hge:B ≤ result1.val:=by
          have h1:i.val < result1.val:=hgt
          omega
        have hdenpos:0 < max p0.val p1.val*min p0.val p1.val:=by
          rw[← hVden]; exact hdpos
        have hcross:=hresult_post.1 result1 rfl
        rw[hVval,hVden] at hcross
        cases round_up with
        | false =>
          simp only[a96,Bool.false_eq_true,if_false] at hcross
          have hle:B*(max p0.val p1.val*min p0.val p1.val) ≤ result1.val*(max p0.val p1.val*min p0.val p1.val) := Nat.mul_le_mul_right _ hge
          have hcomm:(B-1)*(max p0.val p1.val*min p0.val p1.val) = B*(max p0.val p1.val*min p0.val p1.val) - (max p0.val p1.val*min p0.val p1.val):=by
            rw[Nat.sub_mul,one_mul]
          have hlt2:(B-1)*(max p0.val p1.val*min p0.val p1.val) < B*(max p0.val p1.val*min p0.val p1.val) := (Nat.mul_lt_mul_right hdenpos).mpr (by have:=a22; omega)
          omega
        | true =>
          simp only[a96,if_true] at hcross
          rcases hcross.2 with h0|hlt
          · have:=a22; omega
          · have hle:(B-1)*(max p0.val p1.val*min p0.val p1.val) ≤ (result1.val-1)*(max p0.val p1.val*min p0.val p1.val) := Nat.mul_le_mul_right _ (by omega);exact lt_of_le_of_lt hle hlt
      · rw[if_neg hgt] at h10
        obtain⟨i1,hi1_cast,h11⟩:=a9 h10
        have hr_eq:r=RO
            (AmountDeltaU64.Valid i1):=(a11 h11).symm
        subst hr_eq;simp only[a105]
        have hi1_val:i1.val=result1.val:=by
          have hle:result1.val ≤ B-1:=by
            have h1:¬ i.val < result1.val:=hgt
            omega
          have hspec:(lift (UScalar.cast .U64 result1) :
              Result U64) ⦃ z => z.val=result1.val ⦄:=by
            step*;simp_all only [UScalar.cast_val_eq]
            have h2:(2:Nat)^UScalarTy.U64.numBits=B:=rfl
            rw[h2];exact Nat.mod_eq_of_lt (by have:=a22; omega)
          exact a10 (m:=lift (UScalar.cast .U64 result1))
            (x:=i1) hspec hi1_cast
        rw[hi1_val]
        have hcross:=hresult_post.1 result1 rfl
        rwa [hVval,hVden] at hcross
theorem a110 {α ε:Type} {r:core.result.Result α ε}
    {cf} (h:branch r=Result.ok cf) :
    (∃ v, r=RO v ∧
      cf=ControlFlow.Continue v) ∨
    (∃ e, r=RE e ∧
      cf=ControlFlow.Break (RE e)):=by
  cases r with
  | Ok v =>
    simp only[branch] at h;exact Or.inl ⟨v,rfl,(a11 h).symm⟩
  | Err e =>
    simp only[branch] at h;exact Or.inr ⟨e,rfl,(a11 h).symm⟩
theorem a111 {α:Type} {e:ErrorCode} {x:α}
    (h:from_residual
      α (FromSame ErrorCode)
      (RE e)=Result.ok (RO x)) :
    False:=by
  simp only[from_residual,
    FromSame.from] at h
  have h2:(RE e:core.result.Result α ErrorCode) =
      RO x:=a11 (by simpa using h)
  simp at h2
theorem a112 {α:Type} {o:Option α} {e:ErrorCode} {r}
    (h:ok_or o e=Result.ok r) :
    (∃ v, o=some v∧r=RO v) ∨
    (o=none∧r=RE e):=by
  cases o with
  | none =>
    simp only[ok_or] at h;exact Or.inr ⟨rfl,(a11 h).symm⟩
  | some v =>
    simp only[ok_or] at h;exact Or.inl ⟨v,rfl,(a11 h).symm⟩
theorem a113 {pr lq:U128} {am:U64}
    {input:Bool} {next:U128}
    (h:get_next_sqrt_price_from_b_round_down pr lq
      am input=Result.ok (RO next)) :
    0 < lq.val ∧
    a96 (¬input) (am.val*B) lq.val
      (if input then next.val-pr.val else pr.val-next.val) ∧
    (input=true → pr.val ≤ next.val) ∧
    (input=false → next.val ≤ pr.val):=by
  have hspec:get_next_sqrt_price_from_b_round_down pr
      lq am input ⦃ r =>
      match r with
      | core.result.Result.Ok next =>
          0 < lq.val ∧
          a96 (¬input) (am.val*B) lq.val
            (if input then next.val-pr.val else pr.val-next.val) ∧
          (input=true → pr.val ≤ next.val) ∧
          (input=false → next.val ≤ pr.val)
      | core.result.Result.Err _ => True ⦄:=by
    unfold get_next_sqrt_price_from_b_round_down
    have _:=@a102
    step*
    · simp[Q64_RESOLUTION]
    all_goals
      have hx64:amount_x64.val=am.val*B:=by
        rw[amount_x64_post,i_post];simp[Q64_RESOLUTION,B,Nat.shiftLeft_eq,U128.size, U128.numBits,UScalar.cast_val_eq]
        have hb:=am.hBounds
        simp[B] at hb
        have h1:am.val*2^64 < 2^64*2^64 := (Nat.mul_lt_mul_right (by norm_num:(0:Nat) < 2^64)).mpr hb
        norm_num at h1 ⊢;omega
      have hr_ok:r=RO val:=by
        have hcf2:cf=ControlFlow.Continue val:=by
          assumption
        cases r with
        | Ok u =>
          dsimp only at cf_post;rw[cf_post] at hcf2
          injection hcf2 with h2
          rw[h2]
        | Err e =>
          dsimp only at cf_post;rw[cf_post] at hcf2;simp at hcf2
      rw[hr_ok] at r_post;dsimp only at r_post;rw[hx64] at r_post
    · cases o with
      | none => simp[ok_or]
      | some z =>
        simp only[ok_or];dsimp only at o_post;refine (WP.spec_ok _).mpr ⟨r_post.2,?_,by omega,by intro hh; simp_all⟩;rw[o_post.2.1,Nat.add_sub_cancel_left]
        have hinput:input=true:=by assumption
        subst hinput;exact r_post.1
    · cases o with
      | none => simp[ok_or]
      | some z =>
        simp only[ok_or];dsimp only at o_post;refine (WP.spec_ok _).mpr ⟨r_post.2,?_,by intro hh; simp_all,by omega⟩;rw[o_post.2.1,Nat.sub_sub_self o_post.1]
        have hinput:input=false:=by
          cases input with
          | true => simp_all
          | false => rfl
        subst hinput;exact r_post.1
  exact a10 (m:=get_next_sqrt_price_from_b_round_down
    pr lq am input) (x:=RO next) hspec h
theorem a114 {pr lq:U128} {am:U64}
    {input:Bool} {next:U128}
    (hprice:4295048016 ≤ pr.val ∧
      pr.val≤79226673515401279992447579055)
    (h:get_next_sqrt_price_from_a_round_up pr lq
      am input=Result.ok (RO next)) :
    4295048016 ≤ next.val ∧
    next.val≤79226673515401279992447579055 ∧
    (am.val=0 → next.val=pr.val) ∧
    (am.val≠0 →
      a96 true (lq.val*pr.val*B)
        (if input then lq.val*B+am.val*pr.val
         else lq.val*B-am.val*pr.val) next.val ∧
      (input=false → am.val*pr.val < lq.val*B)):=by
  unfold get_next_sqrt_price_from_a_round_up at h
  by_cases hamt0:am=0#u64
  · simp[hamt0] at h
    have hnext:next=pr:=h.symm
    subst hnext
    have hamt_val:am.val=0:=by simp[hamt0]
    exact⟨hprice.1,hprice.2,fun _ => rfl,fun hh => absurd hamt_val hh⟩
  · simp only[hamt0,if_false] at h
    have hamt_ne:am.val≠0:=by
      intro hc;apply hamt0;apply Std.UScalar.eq_of_val_eq;simp[hc]
    obtain⟨i,hi,h1⟩:=a9 h
    have hi_val:i.val=am.val:=by
      have hspec:(lift (UScalar.cast .U128 am):Result U128) ⦃ z => z.val=am.val ⦄:=by
        step*
      exact a10 (m:=lift (UScalar.cast .U128 am)) (x:=i) hspec hi
    obtain⟨product,hproduct,h2⟩:=a9 h1
    have hVproduct:V product=pr.val*am.val :=
      by rw[a10 (m:=mul_u256 pr i) (x:=product) (a95 pr i) hproduct,hi_val]
    obtain⟨um,hum,h3⟩:=a9 h2
    have hVum:V um=lq.val*pr.val :=
      a10 (m:=mul_u256 lq pr) (x:=um) (a95 lq pr) hum
    obtain⟨o,ho,h4⟩:=a9 h3
    have ho_post:=a10 (m:=checked_shift_word_left um) (x:=o) (a85 um) ho
    obtain⟨r,hr,h5⟩:=a9 h4
    obtain⟨cf,hcf,h6⟩:=a9 h5
    rcases a112 hr with ⟨val,ho_eq,hr_eq⟩|⟨ho_eq,hr_eq⟩
    · subst hr_eq
      rcases a110 hcf with ⟨val2,hr_eq2,hcf_eq⟩|⟨e,hr_eq2,hcf_eq⟩
      · injection hr_eq2 with hval2;subst hval2; subst hcf_eq;dsimp only at h6;rw[ho_eq] at ho_post;dsimp only at ho_post
        have hVval:V val=lq.val*pr.val*B:=by
          rw[ho_post.2,hVum]
        obtain⟨um1,hum1,h7⟩:=a9 h6
        have hum1_post:=a10 (m:=new 0#u128 lq) (x:=um1) (a50 0#u128 lq) hum1
        have hVum1:V um1=lq.val:=by
          rw[hum1_post.2.2.2.2]; simp
        obtain⟨lsl,hlsl,h8⟩:=a9 h7
        have hlsl_post:=a10 (m:=shift_word_left um1) (x:=lsl) (a84 um1) hlsl
        have hliqB:lq.val < B^2:=by
          have hb:=lq.hBounds
          simp[B] at hb ⊢; omega
        have hpriceB:pr.val < B^2:=by
          have hb:=pr.hBounds
          simp[B] at hb ⊢; omega
        have hamtB:am.val < B:=by
          have hb:=am.hBounds
          simp[B] at hb ⊢; omega
        have hVlsl:V lsl=lq.val*B:=by
          rw[hlsl_post.2.2,hVum1];apply Nat.mod_eq_of_lt
          have h1:lq.val*B < B^2*B := (Nat.mul_lt_mul_right a22).mpr hliqB
          have h2:B^2*B < B^4:=by
            have hB:1 < B:=by unfold B; norm_num
            calc B^2*B=B^3:=by ring
            _ < B^4:=Nat.pow_lt_pow_right hB (by norm_num)
          omega
        have hden_cross:∀ (den:U256), V den=(if input then lq.val*B+am.val*pr.val
              else lq.val*B-am.val*pr.val) →
            (input=false → am.val*pr.val < lq.val*B) →
            (div_round_up_if_u256 val den true >>= fun r1 => branch r1 >>= fun cf1 => match cf1 with
              | ControlFlow.Continue val1 =>
                  if val1 < math.tick_math.MIN_SQRT_PRICE_X64 then ok (RE ErrorCode.TokenMinSubceeded)
                  else if val1 > math.tick_math.MAX_SQRT_PRICE_X64 then ok (RE ErrorCode.TokenMaxExceeded)
                  else ok (RO val1)
              | ControlFlow.Break residual =>
                  from_residual
                    U128 (FromSame ErrorCode) residual) =
              Result.ok (RO next) →
            4295048016 ≤ next.val ∧
            next.val≤79226673515401279992447579055 ∧
            a96 true (lq.val*pr.val*B)
              (if input then lq.val*B+am.val*pr.val
               else lq.val*B-am.val*pr.val) next.val:=by
          intro den hVden hlt hdiv
          obtain⟨r1,hr1,h9⟩:=a9 hdiv
          have hr1_post:=a104 hr1
          obtain⟨cf1,hcf1,h10⟩:=a9 h9
          rcases a110 hcf1 with ⟨val1,hr1_eq,hcf1_eq⟩|⟨e,hr1_eq,hcf1_eq⟩
          · subst hr1_eq; subst hcf1_eq;dsimp only at hr1_post h10;rw[hVval,hVden] at hr1_post
            by_cases hmin:val1 < math.tick_math.MIN_SQRT_PRICE_X64
            · rw[if_pos hmin] at h10;simp at h10
            · rw[if_neg hmin] at h10
              by_cases hmax:val1 > math.tick_math.MAX_SQRT_PRICE_X64
              · rw[if_pos hmax] at h10;simp at h10
              · rw[if_neg hmax] at h10
                have hnext:next=val1:=by
                  have h2:=a11 h10
                  injection h2 with h3
                  exact h3.symm
                subst hnext;refine⟨?_,?_,hr1_post⟩
                · have h1:¬ next.val < 4295048016:=by
                    intro hc; apply hmin;simp[math.tick_math.MIN_SQRT_PRICE_X64,hc]
                  omega
                · have h1:¬ 79226673515401279992447579055 < next.val:=by
                    intro hc; apply hmax;simp[math.tick_math.MAX_SQRT_PRICE_X64,hc]
                  omega
          · subst hcf1_eq;exact absurd h10 (fun hh => a111 hh)
        cases input with
        | true =>
          simp only[if_true] at h8 ⊢
          obtain⟨den,hden,h9⟩:=a9 h8
          have hVden:V den=lq.val*B+am.val*pr.val:=by
            have hadd:=a10 (m:=add lsl product) (x:=den) (a77 lsl product) hden
            rw[hadd,hVlsl,hVproduct,Nat.mul_comm pr.val am.val];apply Nat.mod_eq_of_lt
            have h1:lq.val*B < B^3:=by
              calc lq.val*B < B^2*B :=
                    (Nat.mul_lt_mul_right a22).mpr hliqB
              _=B^3:=by ring
            have h2:am.val*pr.val < B^3:=by
              calc am.val*pr.val < B*B^2 :=
                    Nat.mul_lt_mul_of_lt_of_le hamtB (le_of_lt hpriceB) (by omega)
              _=B^3:=by ring
            have h3:B^3+B^3 ≤ B^4:=by
              have hB:2 ≤ B:=B_ge
              calc B^3+B^3=2*B^3:=by ring
              _ ≤ B*B^3:=Nat.mul_le_mul_right _ hB
              _=B^4:=by ring
            omega
          obtain⟨hmin,hmax,hcross⟩ := hden_cross den (by simp[hVden]) (by intro hh; simp at hh) h9
          exact⟨hmin,hmax,fun hh => absurd hh hamt_ne, fun _ => ⟨hcross,fun hh => by simp at hh⟩⟩
        | false =>
          simp only[Bool.false_eq_true,if_false] at h8 ⊢
          obtain⟨b,hb,h9⟩:=a9 h8
          have hb_post:=a10 (m:=lte lsl product) (x:=b) (a82 lsl product) hb
          cases b with
          | true =>
            simp only[if_true] at h9;simp at h9
          | false =>
            simp only[Bool.false_eq_true,if_false] at h9
            have hlt:am.val*pr.val < lq.val*B:=by
              have h1:¬ V lsl ≤ V product:=by
                intro hc
                have h2:(false:Bool)=true:=hb_post.mpr hc
                simp at h2
              rw[hVlsl,hVproduct,Nat.mul_comm pr.val am.val] at h1;omega
            obtain⟨den,hden,h10⟩:=a9 h9
            have hVden:V den=lq.val*B-am.val*pr.val:=by
              have hsub:=a10 (m:=sub lsl product) (x:=den) (a78 lsl product) hden
              rw[hsub,hVlsl,hVproduct,Nat.mul_comm pr.val am.val]
              have h1:lq.val*B+B^4-am.val*pr.val = B^4+(lq.val*B-am.val*pr.val):=by omega
              rw[h1,Nat.add_mod_left];apply Nat.mod_eq_of_lt
              have h2:lq.val*B < B^4:=by
                calc lq.val*B < B^2*B :=
                      (Nat.mul_lt_mul_right a22).mpr hliqB
                _=B^3:=by ring
                _ < B^4:=Nat.pow_lt_pow_right (by unfold B; norm_num) (by norm_num)
              omega
            obtain⟨hmin,hmax,hcross⟩ := hden_cross den (by simp[hVden]) (fun _ => hlt) h10
            exact⟨hmin,hmax,fun hh => absurd hh hamt_ne, fun _ => ⟨hcross,fun _ => hlt⟩⟩
      · subst hcf_eq;exact absurd h6 (fun hh => a111 hh)
    · subst hr_eq
      rcases a110 hcf with ⟨v,hr_eq2,hcf_eq⟩|⟨e,hr_eq2,hcf_eq⟩
      · simp at hr_eq2
      · subst hcf_eq;exact absurd h6 (fun hh => a111 hh)
def NumA (p q lq:U128):Nat :=
  lq.val*(max p.val q.val-min p.val q.val)*B
def DenA (p q:U128):Nat:=max p.val q.val*min p.val q.val
def NumB (p q lq:U128):Nat :=
  lq.val*(max p.val q.val-min p.val q.val)
theorem a115 {p q lq:U128} {round_up:Bool}
    {v:U64}
    (h:get_amount_delta_b p q lq round_up =
      Result.ok (RO v)) :
    a96 round_up (NumB p q lq) B v.val:=by
  unfold get_amount_delta_b at h
  obtain⟨r,hr,h1⟩:=a9 h
  have hr_post:=a10 (m:=try_get_amount_delta_b p q
    lq round_up) (x:=r) (a108 p q lq round_up) hr
  cases r with
  | Err e => simp at h1
  | Ok adu =>
    cases adu with
    | Valid v2 =>
      dsimp only at h1 hr_post
      have hv:v=v2:=by
        have h2:=a11 h1
        injection h2 with h3
        exact h3.symm
      subst hv;exact hr_post
    | ExceedsMax e => simp at h1
theorem a116 {p q lq:U128} {round_up:Bool}
    {v:U64}
    (h:get_amount_delta_a p q lq round_up =
      Result.ok (RO v)) :
    a96 round_up (NumA p q lq) (DenA p q) v.val:=by
  unfold get_amount_delta_a at h
  obtain⟨r,hr,h1⟩:=a9 h
  have hr_post:=a109 hr
  cases r with
  | Err e => simp at h1
  | Ok adu =>
    cases adu with
    | Valid v2 =>
      dsimp only at h1 hr_post
      have hv:v=v2:=by
        have h2:=a11 h1
        injection h2 with h3
        exact h3.symm
      subst hv;exact hr_post
    | ExceedsMax e => simp at h1
theorem a117 {p q lq:U128} {ei ab:Bool} {r}
    (h:try_get_amount_fixed_delta p q lq ei
      ab=Result.ok r) :
    a105 ei
      (if ab=ei then NumA p q lq else NumB p q lq)
      (if ab=ei then DenA p q else B) r:=by
  unfold try_get_amount_fixed_delta at h
  cases ei <;> cases ab
  · exact a109 h
  · exact a10 (m:=try_get_amount_delta_b p q lq
      false) (x:=r) (a108 p q lq false) h
  · exact a10 (m:=try_get_amount_delta_b p q lq
      true) (x:=r) (a108 p q lq true) h
  · exact a109 h
theorem a118 {p q lq:U128} {ei ab:Bool}
    {v:U64}
    (h:get_amount_fixed_delta p q lq ei ab =
      Result.ok (RO v)) :
    a96 ei
      (if ab=ei then NumA p q lq else NumB p q lq)
      (if ab=ei then DenA p q else B) v.val:=by
  unfold get_amount_fixed_delta at h
  cases ei <;> cases ab
  · exact a116 h
  · exact a115 h
  · exact a115 h
  · exact a116 h
theorem a119 {p q lq:U128} {ei ab:Bool}
    {v:U64}
    (h:get_amount_unfixed_delta p q lq ei ab =
      Result.ok (RO v)) :
    a96 (¬ei)
      (if ab=ei then NumB p q lq else NumA p q lq)
      (if ab=ei then B else DenA p q) v.val:=by
  unfold get_amount_unfixed_delta at h
  cases ei <;> cases ab
  · exact a115 h
  · exact a116 h
  · exact a116 h
  · exact a115 h
theorem a120 {ai ao am:U64} {fr:U16}
    {next:U128} {s:SwapStepComputation}
    {ei ceil_fee:Bool}
    (h:(do
      let ao1 ←
        if ei then ok ao
        else if ao > am then ok am else ok ao
      if ceil_fee then do
        let i3 ← lift (UScalar.cast .U128 ai)
        let i4 ← lift (UScalar.cast .U128 fr)
        let i5 ← lift (UScalar.cast .U128 fr)
        let i6 ← FEE_RATE_MUL_VALUE-i5
        let r5 ← checked_mul_div_round_up i3 i4 i6
        let cf5 ← branch r5
        match cf5 with
        | ControlFlow.Continue val5 =>
          let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
          let cf6 ← branch r6
          match cf6 with
          | ControlFlow.Continue val6 =>
            ok (RO
              { amount_in:=ai,amount_out:=ao1,next_price:=next,fee_amount:=val6 })
          | ControlFlow.Break residual =>
            from_residual
              SwapStepComputation
              ErrorCode.Insts.CoreConvertFromTryFromIntError residual
        | ControlFlow.Break residual =>
          from_residual
            SwapStepComputation
            (FromSame ErrorCode) residual
      else do
        let fa ← am-ai
        ok (RO
          { amount_in:=ai,amount_out:=ao1,next_price:=next,fee_amount:=fa }))=Result.ok (RO s)) :
    s.next_price=next∧s.amount_in=ai ∧
    s.amount_out.val ≤ ao.val ∧
    (ei=false → s.amount_out.val ≤ am.val) ∧
    (ceil_fee=true →
      a96 true (ai.val*fr.val)
        (1000000-fr.val) s.fee_amount.val) ∧
    (ceil_fee=false → s.fee_amount.val=am.val-ai.val):=by
  obtain⟨ao1,hout1,h1⟩:=a9 h
  have hout1_le:ao1.val ≤ ao.val:=by
    cases ei with
    | true =>
      simp only[if_true] at hout1
      have:ao1=ao:=(a11 hout1).symm
      rw[this]
    | false =>
      simp only[Bool.false_eq_true,if_false] at hout1
      by_cases hgt:ao > am
      · rw[if_pos hgt] at hout1
        have:ao1=am:=(a11 hout1).symm
        have h2:am.val < ao.val:=hgt
        rw[this]; omega
      · rw[if_neg hgt] at hout1
        have:ao1=ao:=(a11 hout1).symm
        rw[this]
  have hout1_cap:ei=false → ao1.val ≤ am.val:=by
    intro hexact;subst hexact;simp only[Bool.false_eq_true,if_false] at hout1
    by_cases hgt:ao > am
    · rw[if_pos hgt] at hout1
      have:ao1=am:=(a11 hout1).symm
      rw[this]
    · rw[if_neg hgt] at hout1
      have:ao1=ao:=(a11 hout1).symm
      have h2:¬ am.val < ao.val:=hgt
      rw[this]; omega
  cases ceil_fee with
  | true =>
    simp only[if_true] at h1
    obtain⟨i3,hi3,h2⟩:=a9 h1
    obtain⟨i4,hi4,h3⟩:=a9 h2
    obtain⟨i5,hi5,h4⟩:=a9 h3
    obtain⟨i6,hi6,h5⟩:=a9 h4
    have hi3_val:i3.val=ai.val:=by
      have hspec:(lift (UScalar.cast .U128 ai):Result U128) ⦃ z => z.val=ai.val ⦄:=by step*
      exact a10 (m:=lift (UScalar.cast .U128 ai)) (x:=i3)
        hspec hi3
    have hi4_val:i4.val=fr.val:=by
      have hspec:(lift (UScalar.cast .U128 fr):Result U128) ⦃ z => z.val=fr.val ⦄:=by step*
      exact a10 (m:=lift (UScalar.cast .U128 fr)) (x:=i4)
        hspec hi4
    have hi5_val:i5.val=fr.val:=by
      have hspec:(lift (UScalar.cast .U128 fr):Result U128) ⦃ z => z.val=fr.val ⦄:=by step*
      exact a10 (m:=lift (UScalar.cast .U128 fr)) (x:=i5)
        hspec hi5
    have hfee_lt:fr.val < 1000000:=by
      have hb:=fr.hBounds
      simp at hb; omega
    have hi6_val:i6.val=1000000-fr.val:=by
      have hspec:(HSub.hSub FEE_RATE_MUL_VALUE i5) ⦃ z => z.val=1000000-fr.val ⦄:=by
        step*
        · simp[FEE_RATE_MUL_VALUE,hi5_val];omega
        · rw[z_post,hi5_val];simp[FEE_RATE_MUL_VALUE]
      exact a10 (m:=HSub.hSub FEE_RATE_MUL_VALUE i5)
        (x:=i6) hspec hi6
    obtain⟨r5,hr5,h6⟩:=a9 h5
    have hr5_post:=a10 (m:=checked_mul_div_round_up
      i3 i4 i6) (x:=r5) (a101 i3 i4 i6) hr5
    obtain⟨cf5,hcf5,h7⟩:=a9 h6
    rcases a110 hcf5 with ⟨val5,hr5_eq,hcf5_eq⟩|⟨e,hr5_eq,hcf5_eq⟩
    · subst hr5_eq; subst hcf5_eq;dsimp only at hr5_post h7;rw[hi3_val,hi4_val,hi6_val] at hr5_post
      obtain⟨r6,hr6,h8⟩:=a9 h7
      have hr6_post:=by
        have hspec:(U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
            val5) ⦃ r => match r with
            | core.result.Result.Ok v => v.val=val5.val
            | core.result.Result.Err _ => B ≤ val5.val ⦄:=by
          unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from
            core.num.tryFromUScalar
          step*
          all_goals simp_all [B,U64.max,U64.numBits] <;> omega
        exact a10 (m := U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5)
          (x:=r6) hspec hr6
      obtain⟨cf6,hcf6,h9⟩:=a9 h8
      rcases a110 hcf6 with ⟨val6,hr6_eq,hcf6_eq⟩|⟨e,hr6_eq,hcf6_eq⟩
      · subst hr6_eq; subst hcf6_eq;dsimp only at hr6_post h9
        have hs:s=⟨ai,ao1,next,val6⟩:=by
          have h2:=a11 h9
          injection h2 with h3
          exact h3.symm
        subst hs;refine⟨rfl,rfl,hout1_le,hout1_cap,fun _ => ?_,fun hh => by simp at hh⟩;rw[hr6_post];exact hr5_post
      · subst hcf6_eq;simp only[from_residual] at h9
        obtain⟨v,hv,h10⟩:=a9 h9
        have h2:=a11 h10
        simp at h2
    · subst hcf5_eq;exact absurd h7 (fun hh => a111 hh)
  | false =>
    simp only[Bool.false_eq_true,if_false] at h1
    obtain⟨fa,hfee,h2⟩:=a9 h1
    have hfee_val:fa.val=am.val-ai.val:=by
      simp only[HSub.hSub,Std.UScalar.sub] at hfee
      by_cases hlt:am.val < ai.val
      · simp[hlt] at hfee
      · simp[hlt] at hfee;rw[← hfee];simp only[Std.UScalar.val,BitVec.toNat_ofNat];apply Nat.mod_eq_of_lt
        have hb:=am.hBounds
        simp at hb;show am.val-ai.val < 2^64;omega
    have hs:s=⟨ai,ao1,next,fa⟩:=by
      have h3:=a11 h2
      injection h3 with h4
      exact h4.symm
    subst hs;exact⟨rfl,rfl,hout1_le,hout1_cap,fun hh => by simp at hh,
      fun _ => hfee_val⟩
theorem a121 {num den q c:Nat} (hden:0 < den)
    (h:a96 true num den q) (hle:num ≤ c*den):q ≤ c:=by
  by_contra hc
  push_neg at hc
  simp only[a96,if_true] at h
  rcases h.2 with h0|hlt
  · omega
  · have hle2:c*den≤(q-1)*den :=
      Nat.mul_le_mul_right den (by omega)
    omega
theorem a122 {am fee calcv ai:Nat}
    (hfee:fee < 1000000)
    (hcalc:a96 false (am*(1000000-fee)) 1000000 calcv)
    (hin:ai ≤ calcv) :
    ai*fee≤(am-ai)*(1000000-fee):=by
  simp only[a96,Bool.false_eq_true,if_false] at hcalc
  have hcalc_le:calcv ≤ am:=by
    by_contra hc
    push_neg at hc
    have h1:am*1000000 < calcv*1000000 :=
      (Nat.mul_lt_mul_right (by norm_num:0 < 1000000)).mpr hc
    have h2:am*(1000000-fee) ≤ am*1000000 :=
      Nat.mul_le_mul_left am (by omega)
    omega
  have hin_le:ai ≤ am:=le_trans hin hcalc_le
  have h1:ai*1000000 ≤ am*(1000000-fee) :=
    le_trans (Nat.mul_le_mul_right 1000000 hin) hcalc.1
  have e1:ai*1000000 =
      ai*(1000000-fee)+ai*fee:=by
    rw[← Nat.mul_add,Nat.sub_add_cancel (le_of_lt hfee)]
  have e2:(am-ai)*(1000000-fee) =
      am*(1000000-fee)-ai*(1000000-fee):=by
    rw[Nat.sub_mul]
  omega
theorem a123 {am fee calcv ai fa:Nat}
    (hfee:fee < 1000000)
    (hcalc:a96 false (am*(1000000-fee)) 1000000 calcv)
    (hin:ai ≤ calcv)
    (hfee_cross:a96 true (ai*fee) (1000000-fee) fa) :
    ai+fa ≤ am:=by
  have hle:fa ≤ am-ai :=
    a121 (by omega) hfee_cross (a122 hfee hcalc hin)
  have hcalc_le:calcv ≤ am:=by
    simp only[a96,Bool.false_eq_true,if_false] at hcalc
    by_contra hc
    push_neg at hc
    have h1:am*1000000 < calcv*1000000 :=
      (Nat.mul_lt_mul_right (by norm_num:0 < 1000000)).mpr hc
    have h2:am*(1000000-fee) ≤ am*1000000 :=
      Nat.mul_le_mul_left am (by omega)
    omega
  omega
theorem a124 {pr tg next lq am fee calcv
    ai ao fa:Nat} {ei ab:Bool}
    (hfee:fee < 1000000)
    (hbetween:if ab then tg ≤ next∧next ≤ pr
      else pr ≤ next∧next ≤ tg)
    (hin_cross:a96 true
      (if ab then lq*(max pr next-min pr next)*B
       else lq*(max pr next-min pr next))
      (if ab then max pr next*min pr next else B) ai)
    (hout_cross:∃ v, a96 false
      (if ab then lq*(max pr next-min pr next)
       else lq*(max pr next-min pr next)*B)
      (if ab then B else max pr next*min pr next) v ∧
      ao ≤ v)
    (hin_le:ei=true → ai ≤ calcv)
    (hcalc:ei=true →
      a96 false (am*(1000000-fee)) 1000000 calcv)
    (hout_cap:ei=false → ao ≤ am)
    (hfee_post:a96 true (ai*fee) (1000000-fee) fa ∨
      (fa=am-ai∧ei=true)) :
    (if ab then tg ≤ next∧next ≤ pr
     else pr ≤ next∧next ≤ tg) ∧
    (if ab then
      lq*(max pr next-min pr next)*B ≤ ai*(max pr next)*(min pr next) ∧ ao*B ≤ lq*(max pr next-min pr next)
     else
      lq*(max pr next-min pr next) ≤ ai*B ∧ ao*(max pr next)*(min pr next) ≤ lq*(max pr next-min pr next)*B) ∧
    (if ei then ai+fa ≤ am
     else ao ≤ am) ∧
    ai*fee ≤ fa*(1000000-fee):=by
  obtain⟨v,houtv,hout_le⟩:=hout_cross
  have hfee_ineq:ai*fee ≤ fa*(1000000-fee):=by
    rcases hfee_post with h|⟨h,hexact⟩
    · simp only[a96,if_true] at h;exact h.1
    · cases ei with
      | true =>
        rw[h];exact a122 hfee (hcalc rfl) (hin_le rfl)
      | false =>
        simp at hexact
  refine⟨hbetween,?_,?_,hfee_ineq⟩
  · cases ab with
    | true =>
      simp only[if_true] at hin_cross houtv ⊢;simp only[a96,if_true] at hin_cross;simp only[a96,Bool.false_eq_true,if_false] at houtv;constructor
      · have h:=hin_cross.1;calc lq*(max pr next-min pr next)*B ≤
            ai*(max pr next*min pr next):=h
        _=ai*max pr next*min pr next:=by ring
      · calc ao*B ≤ v*B:=Nat.mul_le_mul_right B hout_le
        _ ≤ lq*(max pr next-min pr next):=houtv.1
    | false =>
      simp only[Bool.false_eq_true,if_false] at hin_cross houtv ⊢;simp only[a96,if_true] at hin_cross;simp only[a96,Bool.false_eq_true,if_false] at houtv;constructor
      · exact hin_cross.1
      · calc ao*max pr next*min pr next = ao*(max pr next*min pr next):=by ring
        _ ≤ v*(max pr next*min pr next) := Nat.mul_le_mul_right _ hout_le
        _ ≤ lq*(max pr next-min pr next)*B:=houtv.1
  · cases ei with
    | true =>
      simp only[if_true]
      rcases hfee_post with h|⟨h,-⟩
      · exact a123 hfee (hcalc rfl) (hin_le rfl) h
      · rw[h]
        have hcalc_le:calcv ≤ am:=by
          have hc:=hcalc rfl
          simp only[a96,Bool.false_eq_true,if_false] at hc
          by_contra hcon
          push_neg at hcon
          have h1:am*1000000 < calcv*1000000 := (Nat.mul_lt_mul_right (by norm_num:0 < 1000000)).mpr hcon
          have h2:am*(1000000-fee) ≤ am*1000000 := Nat.mul_le_mul_left am (by omega)
          omega
        have hin2:=hin_le rfl
        omega
    | false =>
      simp only[Bool.false_eq_true,if_false];exact hout_cap rfl
theorem a125 {liq pr tg next calcv:Nat}
    (hprice:0 < pr) (htarget:tg ≤ pr)
    (hfixed_gt:calcv*(pr*tg) < liq*(pr-tg)*B)
    (hnext_exact:liq*(pr-next)*B ≤ calcv*(pr*next)) :
    tg ≤ next:=by
  by_contra hc
  push_neg at hc
  have hliq:0 < liq:=by
    by_contra h0
    push_neg at h0
    have:liq=0:=by omega
    subst this;simp at hfixed_gt
  have hnext_pos:0 < next:=by
    by_contra h0
    push_neg at h0
    have:next=0:=by omega
    subst this;simp only[Nat.sub_zero,Nat.mul_zero] at hnext_exact
    have hpos:0 < liq*pr*B :=
      Nat.mul_pos (Nat.mul_pos hliq hprice) a22
    omega
  have hmono:(liq*(pr-tg)*B)*(pr*next) <
      (liq*(pr-next)*B)*(pr*tg):=by
    have h1:(pr-tg)*next < (pr-next)*tg:=by
      have e1:(pr-tg)*next+tg*next=pr*next:=by
        rw[Nat.sub_mul,Nat.sub_add_cancel (Nat.mul_le_mul_right next htarget)]
      have e2:(pr-next)*tg+next*tg=pr*tg:=by
        rw[Nat.sub_mul,Nat.sub_add_cancel
          (Nat.mul_le_mul_right tg (le_trans (le_of_lt hc) htarget))]
      have h2:pr*next < pr*tg := (Nat.mul_lt_mul_left hprice).mpr hc
      have e3:tg*next=next*tg:=Nat.mul_comm _ _
      omega
    calc (liq*(pr-tg)*B)*(pr*next) =
        (liq*B*pr)*((pr-tg)*next):=by ring
    _ < (liq*B*pr)*((pr-next)*tg) :=
        (Nat.mul_lt_mul_left (Nat.mul_pos (Nat.mul_pos hliq a22) hprice)).mpr h1
    _=(liq*(pr-next)*B)*(pr*tg):=by ring
  have h2:calcv*(pr*tg)*(pr*next) <
      liq*(pr-tg)*B*(pr*next) :=
    (Nat.mul_lt_mul_right (Nat.mul_pos hprice hnext_pos)).mpr hfixed_gt
  have h3:liq*(pr-next)*B*(pr*tg) ≤
      calcv*(pr*next)*(pr*tg) :=
    Nat.mul_le_mul_right _ hnext_exact
  have e:calcv*(pr*tg)*(pr*next) =
      calcv*(pr*next)*(pr*tg):=by ring
  omega
theorem a126 {liq pr tg next am:Nat}
    (hprice:0 < pr) (htarget:pr ≤ tg)
    (hfixed_gt:am*(pr*tg) < liq*(tg-pr)*B)
    (hnext_exact:liq*(next-1-pr)*B <
      am*(pr*(next-1))) :
    next ≤ tg:=by
  by_contra hc
  push_neg at hc
  have hliq:0 < liq:=by
    by_contra h0
    push_neg at h0
    have:liq=0:=by omega
    subst this;simp at hfixed_gt
  have hmono:(liq*(tg-pr)*B)*(pr*(next-1)) ≤
      (liq*(next-1-pr)*B)*(pr*tg):=by
    have h1:(tg-pr)*(next-1)≤(next-1-pr)*tg:=by
      have e1:(tg-pr)*(next-1)+pr*(next-1) = tg*(next-1):=by
        rw[Nat.sub_mul,Nat.sub_add_cancel
          (Nat.mul_le_mul_right (next-1) htarget)]
      have e2:(next-1-pr)*tg+pr*tg = (next-1)*tg:=by
        rw[Nat.sub_mul,Nat.sub_add_cancel
          (Nat.mul_le_mul_right tg (by omega))]
      have h2:pr*tg ≤ pr*(next-1)+pr:=by
        have h3:tg ≤ next-1+1:=by omega
        calc pr*tg ≤ pr*(next-1+1) :=
              Nat.mul_le_mul_left pr h3
        _=pr*(next-1)+pr:=by ring
      have h3:tg*(next-1)=(next-1)*tg:=Nat.mul_comm _ _
      have h4:pr*tg < pr*next := (Nat.mul_lt_mul_left hprice).mpr hc
      have h6:pr*tg ≤ pr*(next-1) := Nat.mul_le_mul_left pr (by omega)
      have e4:pr*(next-1)+pr=pr*next:=by
        have h5:pr*(next-1)+pr*1=pr*next:=by
          rw[← Nat.mul_add,Nat.sub_add_cancel (by omega:1 ≤ next)]
        simpa using h5
      omega
    calc (liq*(tg-pr)*B)*(pr*(next-1)) =
        (liq*B*pr)*((tg-pr)*(next-1)):=by ring
    _≤(liq*B*pr)*((next-1-pr)*tg) :=
        Nat.mul_le_mul_left _ h1
    _=(liq*(next-1-pr)*B)*(pr*tg):=by ring
  have h2:am*(pr*tg)*(pr*(next-1)) <
      liq*(tg-pr)*B*(pr*(next-1)) :=
    (Nat.mul_lt_mul_right (Nat.mul_pos hprice (by omega:0 < next-1))).mpr
      hfixed_gt
  have h3:liq*(next-1-pr)*B*(pr*tg) <
      am*(pr*(next-1))*(pr*tg) :=
    (Nat.mul_lt_mul_right (Nat.mul_pos hprice (by omega:0 < tg))).mpr
      hnext_exact
  have e:am*(pr*tg)*(pr*(next-1)) =
      am*(pr*(next-1))*(pr*tg):=by ring
  omega
theorem a127 {liq pr tg next calcv:Nat}
    (htarget:pr ≤ tg)
    (hfixed_gt:calcv*B < liq*(tg-pr))
    (hnext_exact:liq*(next-pr) ≤ calcv*B) :
    next ≤ tg:=by
  by_contra hc
  push_neg at hc
  have h1:liq*(tg-pr) < liq*(next-pr):=by
    by_cases hliq:liq=0
    · subst hliq; simp at hfixed_gt
    · apply (Nat.mul_lt_mul_left (by omega:0 < liq)).mpr;omega
  omega
theorem a128 {liq pr tg next am:Nat}
    (htarget:tg ≤ pr)
    (hfixed_gt:am*B < liq*(pr-tg))
    (hnext_exact:liq*(pr-(next+1)) < am*B) :
    tg ≤ next:=by
  by_contra hc
  push_neg at hc
  have h1:liq*(pr-tg) ≤ liq*(pr-(next+1)) :=
    Nat.mul_le_mul_left liq (by omega)
  omega
theorem a129 {liq pr next calcv:Nat}
    (hprice:0 < pr) (hnext:0 < next)
    (hcross:a96 true (liq*pr*B)
      (liq*B+calcv*pr) next) :
    next ≤ pr∧liq*(pr-next)*B ≤ calcv*(pr*next):=by
  simp only[a96,if_true] at hcross
  have hnext_le:next ≤ pr:=by
    by_contra hc
    push_neg at hc
    rcases hcross.2 with h0|hlt
    · omega
    · have h1:pr*(liq*B+calcv*pr) ≤
          (next-1)*(liq*B+calcv*pr) :=
        Nat.mul_le_mul_right _ (by omega)
      have e1:pr*(liq*B+calcv*pr) = liq*pr*B+calcv*(pr*pr):=by ring
      omega
  refine⟨hnext_le,?_⟩
  have h1:=hcross.1
  have e1:next*(liq*B+calcv*pr) =
      next*(liq*B)+calcv*(pr*next):=by ring
  have e2:liq*(pr-next)*B+next*(liq*B) =
      liq*pr*B:=by
    have h2:liq*(pr-next)+liq*next=liq*pr:=by
      rw[← Nat.mul_add,Nat.sub_add_cancel hnext_le]
    calc liq*(pr-next)*B+next*(liq*B) =
        (liq*(pr-next)+liq*next)*B:=by ring
    _=liq*pr*B:=by rw[h2]
  omega
theorem a130 {liq pr next am:Nat}
    (hprice:0 < pr) (hnext:0 < next)
    (hlt:am*pr < liq*B)
    (hcross:a96 true (liq*pr*B)
      (liq*B-am*pr) next) :
    pr ≤ next∧(pr < next →
      liq*(next-1-pr)*B < am*(pr*(next-1))):=by
  simp only[a96,if_true] at hcross
  have hliq:0 < liq:=by
    by_contra h0
    push_neg at h0
    have:liq=0:=by omega
    subst this;simp at hlt
  have hprice_le:pr ≤ next:=by
    by_contra hc
    push_neg at hc
    have h1:=hcross.1
    have h2:next*(liq*B-am*pr) ≤ next*(liq*B) :=
      Nat.mul_le_mul_left next (Nat.sub_le _ _)
    have h3:next*(liq*B) < pr*(liq*B) :=
      (Nat.mul_lt_mul_right (Nat.mul_pos hliq a22)).mpr hc
    have e1:pr*(liq*B)=liq*pr*B:=by ring
    omega
  refine⟨hprice_le,fun hlt2 => ?_⟩
  rcases hcross.2 with h0|hlt3
  · omega
  · have e1:(next-1)*(liq*B-am*pr) +
        am*(pr*(next-1))=(next-1)*(liq*B):=by
      have h2:(next-1)*(liq*B-am*pr) = (next-1)*(liq*B)-(next-1)*(am*pr) := Nat.mul_sub _ _ _
      have h3:(next-1)*(am*pr)≤(next-1)*(liq*B) := Nat.mul_le_mul_left _ (le_of_lt hlt)
      have e2:(next-1)*(am*pr) = am*(pr*(next-1)):=by ring
      omega
    have e2:liq*(next-1-pr)*B+liq*pr*B =
        (next-1)*(liq*B):=by
      have h2:liq*(next-1-pr)+liq*pr=liq*(next-1):=by
        rw[← Nat.mul_add,Nat.sub_add_cancel (by omega:pr ≤ next-1)]
      calc liq*(next-1-pr)*B+liq*pr*B =
          (liq*(next-1-pr)+liq*pr)*B:=by ring
      _=liq*(next-1)*B:=by rw[h2]
      _=(next-1)*(liq*B):=by ring
    omega
theorem a131 {ei:Bool} {num den calcv:Nat}
    {adu:AmountDeltaU64}
    (hden:0 < den) (hcalcv:calcv < B)
    (hpost:a105 ei num den (RO adu))
    (hlte:adu.lte (⟨BitVec.ofNat 64 calcv⟩:U64)=Result.ok false) :
    calcv*den < num:=by
  cases adu with
  | Valid v =>
    simp only[AmountDeltaU64.lte] at hlte
    have hv:calcv < v.val:=by
      have h2:=a11 hlte
      simp only[decide_eq_false_iff_not,not_le] at h2
      have h3:(⟨BitVec.ofNat 64 calcv⟩:U64).val < v.val:=h2
      simp only[Std.UScalar.val] at h3
      have hB:calcv < 2^64:=hcalcv
      have h4:(BitVec.ofNat 64 calcv).toNat=calcv:=by
        simp; exact hB
      rw[h4] at h3;exact h3
    simp only[a105] at hpost
    cases ei with
    | true =>
      simp only[a96,if_true] at hpost
      rcases hpost.2 with h0|hlt
      · omega
      · have h1:calcv*den≤(v.val-1)*den := Nat.mul_le_mul_right den (by omega);omega
    | false =>
      simp only[a96,Bool.false_eq_true,if_false] at hpost
      have h1:calcv*den < v.val*den := (Nat.mul_lt_mul_right hden).mpr hv
      omega
  | ExceedsMax e =>
    simp only[a105] at hpost
    have h1:calcv*den≤(B-1)*den :=
      Nat.mul_le_mul_right den (by omega)
    omega
theorem a132 {pr tg next lq:U128}
    {am af uf ai ao:U64}
    {fr:U16} {ei ab:Bool} {calcv:Nat}
    {s:SwapStepComputation}
    (hbetween:if ab then tg.val ≤ next.val∧next.val ≤ pr.val
      else pr.val ≤ next.val∧next.val ≤ tg.val)
    (hfc:a96 ei
      (if ab=ei then NumA pr next lq
       else NumB pr next lq)
      (if ab=ei then DenA pr next else B) af.val)
    (huc:a96 (¬ei)
      (if ab=ei then NumB pr next lq
       else NumA pr next lq)
      (if ab=ei then B else DenA pr next) uf.val)
    (hid:if ei then ai=af∧ao=uf
      else ai=uf∧ao=af)
    (hs_next:s.next_price=next) (hs_in:s.amount_in=ai)
    (hs_out_le:s.amount_out.val ≤ ao.val)
    (hs_cap:ei=false → s.amount_out.val ≤ am.val)
    (hfee_post:a96 true (ai.val*fr.val)
        (1000000-fr.val) s.fee_amount.val ∨
      (s.fee_amount.val=am.val-ai.val∧ei=true))
    (hin_le:ei=true → ai.val ≤ calcv)
    (hcalc:ei=true →
      a96 false (am.val*(1000000-fr.val)) 1000000 calcv) :
    let lo:=min pr.val s.next_price.val
    let hi:=max pr.val s.next_price.val
    (if ab then tg.val ≤ s.next_price.val∧s.next_price.val ≤ pr.val
      else pr.val ≤ s.next_price.val∧s.next_price.val ≤ tg.val) ∧
    (if ab then
      lq.val*(hi-lo)*2^64 ≤ s.amount_in.val*hi*lo ∧ s.amount_out.val*2^64 ≤ lq.val*(hi-lo)
    else
      lq.val*(hi-lo) ≤ s.amount_in.val*2^64 ∧ s.amount_out.val*hi*lo ≤ lq.val*(hi-lo)*2^64) ∧
    (if ei then s.amount_in.val+s.fee_amount.val ≤ am.val
      else s.amount_out.val ≤ am.val) ∧
    s.amount_in.val*fr.val ≤
      s.fee_amount.val*(1000000-fr.val):=by
  have hfee_lt:fr.val < 1000000:=by
    have hb:=fr.hBounds
    simp at hb;omega
  have hin_cross:a96 true
      (if ab then lq.val*(max pr.val next.val - min pr.val next.val)*B
       else lq.val*(max pr.val next.val-min pr.val next.val))
      (if ab then max pr.val next.val*min pr.val next.val else B)
      ai.val:=by
    cases ei <;> cases ab <;>
      simp only[Bool.false_eq_true,if_false,if_true,Bool.not_false, Bool.not_true] at hfc huc hid ⊢ <;>
      simp only[NumA,NumB,DenA,decide_eq_true_eq] at hfc huc
    · rw[hid.1]; exact huc
    · rw[hid.1]; exact huc
    · rw[hid.1]; exact hfc
    · rw[hid.1]; exact hfc
  have hout_cross:∃ v, a96 false
      (if ab then lq.val*(max pr.val next.val - min pr.val next.val)
       else lq.val*(max pr.val next.val-min pr.val next.val)*B)
      (if ab then B else max pr.val next.val*min pr.val next.val) v ∧
      s.amount_out.val ≤ v:=by
    cases ei <;> cases ab <;>
      simp only[Bool.false_eq_true,if_false,if_true,Bool.not_false, Bool.not_true] at hfc huc hid <;>
      simp only[NumA,NumB,DenA,decide_eq_true_eq] at hfc huc
    · exact⟨af.val,hfc,by rw[hid.2] at hs_out_le; exact hs_out_le⟩
    · exact⟨af.val,hfc,by rw[hid.2] at hs_out_le; exact hs_out_le⟩
    · exact⟨uf.val,huc,by rw[hid.2] at hs_out_le; exact hs_out_le⟩
    · exact⟨uf.val,huc,by rw[hid.2] at hs_out_le; exact hs_out_le⟩
  have hfee_post2:a96 true (s.amount_in.val*fr.val)
        (1000000-fr.val) s.fee_amount.val ∨
      (s.fee_amount.val=am.val-s.amount_in.val∧ei=true):=by
    rw[hs_in];exact hfee_post
  have habs:=a124 (pr:=pr.val) (tg:=tg.val)
    (next:=next.val) (lq:=lq.val) (am:=am.val)
    (fee:=fr.val) (calcv:=calcv) (ai:=s.amount_in.val)
    (ao:=s.amount_out.val) (fa:=s.fee_amount.val)
    (ei:=ei) (ab:=ab) hfee_lt hbetween
    (by rw[hs_in]; exact hin_cross) hout_cross
    (fun hh => by rw[hs_in]; exact hin_le hh) hcalc hs_cap hfee_post2
  dsimp only;rw[hs_next];exact habs
theorem a133 {pr tg next lq:U128}
    {am calcU af:U64} {ei ab:Bool}
    {adu:AmountDeltaU64}
    (hprice:4295048016 ≤ pr.val ∧
      pr.val≤79226673515401279992447579055)
    (htarget:4295048016 ≤ tg.val ∧
      tg.val≤79226673515401279992447579055)
    (hdir:if ab then tg.val ≤ pr.val else pr.val ≤ tg.val)
    (hadu:a105 ei
      (if ab=ei then NumA pr tg lq
       else NumB pr tg lq)
      (if ab=ei then DenA pr tg else B)
      (RO adu))
    (hlte:adu.lte calcU=Result.ok false)
    (hfc:a96 ei
      (if ab=ei then NumA pr next lq
       else NumB pr next lq)
      (if ab=ei then DenA pr next else B) af.val)
    (hnext:get_next_sqrt_price pr lq calcU
      ei ab=Result.ok (RO next)) :
    (if ab then tg.val ≤ next.val∧next.val ≤ pr.val
     else pr.val ≤ next.val∧next.val ≤ tg.val) ∧
    (ei=true → af.val ≤ calcU.val):=by
  have hcalc_lt:calcU.val < B:=by
    have hb:=calcU.hBounds
    simp[B] at hb;exact hb
  cases ei <;> cases ab
  ·
    simp only[Bool.false_eq_true,if_false,if_true] at hdir hadu hfc ⊢;unfold get_next_sqrt_price at hnext;simp only[if_true] at hnext
    have hgn:=a114 hprice hnext
    have hfixed_gt:calcU.val*(pr.val*tg.val) <
        lq.val*(tg.val-pr.val)*B:=by
      have hgt:=a131 (ei:=false)
        (num:=NumA pr tg lq) (den:=DenA pr tg)
        (calcv:=calcU.val) (adu:=adu)
        (by unfold DenA; exact Nat.mul_pos (by omega) (by omega)) hcalc_lt hadu (by
          have hval:(⟨BitVec.ofNat 64 calcU.val⟩:U64)=calcU:=by
            apply Std.UScalar.eq_of_val_eq;simp only[Std.UScalar.val]
            have hb:calcU.val < 2^64:=hcalc_lt
            simp[hb]
          rw[hval]; exact hlte)
      unfold NumA DenA at hgt
      have hmax:max pr.val tg.val=tg.val := max_eq_right hdir
      have hmin:min pr.val tg.val=pr.val := min_eq_left hdir
      rw[hmax,hmin] at hgt
      have e:calcU.val*(tg.val*pr.val) = calcU.val*(pr.val*tg.val):=by ring
      omega
    by_cases hamt0:calcU.val=0
    · have hnext_eq:=hgn.2.2.1 hamt0;exact⟨⟨by omega,by omega⟩,fun hh => by simp at hh⟩
    · have hcross:=(hgn.2.2.2 hamt0).1;simp only[Bool.false_eq_true,if_false] at hcross
      have hlt:=(hgn.2.2.2 hamt0).2 rfl
      have hexact:=a130 (by omega) (by omega) hlt hcross
      have hnext_le:next.val ≤ tg.val:=by
        by_contra hc
        push_neg at hc
        have h1:=hexact.2 (by omega)
        exact absurd (a126 (by omega) hdir hfixed_gt h1)
          (by omega)
      exact⟨⟨hexact.1,hnext_le⟩,fun hh => by simp at hh⟩
  ·
    simp only[Bool.false_eq_true,if_false,if_true] at hdir hadu hfc ⊢;unfold get_next_sqrt_price at hnext;simp only[Bool.false_eq_true,if_false] at hnext
    have hgn:=a113 hnext
    have hfixed_gt:calcU.val*B <
        lq.val*(pr.val-tg.val):=by
      have hgt:=a131 (ei:=false)
        (num:=NumB pr tg lq) (den:=B)
        (calcv:=calcU.val) (adu:=adu) a22 hcalc_lt hadu (by
          have hval:(⟨BitVec.ofNat 64 calcU.val⟩:U64)=calcU:=by
            apply Std.UScalar.eq_of_val_eq;simp only[Std.UScalar.val]
            have hb:calcU.val < 2^64:=hcalc_lt
            simp[hb]
          rw[hval]; exact hlte)
      unfold NumB at hgt
      have hmax:max pr.val tg.val=pr.val := max_eq_left hdir
      have hmin:min pr.val tg.val=tg.val := min_eq_right hdir
      rw[hmax,hmin] at hgt;exact hgt
    have hnext_le:next.val ≤ pr.val:=hgn.2.2.2 rfl
    have htarget_le:tg.val ≤ next.val:=by
      by_contra hc
      push_neg at hc
      have hcross:=hgn.2.1
      simp only[Bool.not_false,Bool.false_eq_true,if_false] at hcross;simp only[a96,if_true] at hcross
      rcases hcross.2 with h0|hlt
      · omega
      · have hexact:lq.val*(pr.val-(next.val+1)) < calcU.val*B:=by
          have e1:(pr.val-next.val-1)*lq.val = lq.val*(pr.val-(next.val+1)):=by
            rw[Nat.mul_comm]
            congr 1
          have e2:calcU.val*B=calcU.val*B:=rfl
          omega
        exact absurd (a128 hdir hfixed_gt hexact) (by omega)
    exact⟨⟨htarget_le,hnext_le⟩,fun hh => by simp at hh⟩
  ·
    simp only[Bool.false_eq_true,if_false,if_true] at hadu hfc ⊢;unfold get_next_sqrt_price at hnext;simp only[reduceCtorEq,if_false] at hnext
    have hgn:=a113 hnext
    have hfixed_gt:calcU.val*B <
        lq.val*(tg.val-pr.val):=by
      have hgt:=a131 (ei:=true)
        (num:=NumB pr tg lq) (den:=B)
        (calcv:=calcU.val) (adu:=adu) a22 hcalc_lt hadu (by
          have hval:(⟨BitVec.ofNat 64 calcU.val⟩:U64)=calcU:=by
            apply Std.UScalar.eq_of_val_eq;simp only[Std.UScalar.val]
            have hb:calcU.val < 2^64:=hcalc_lt
            simp[hb]
          rw[hval]; exact hlte)
      unfold NumB at hgt
      have hmax:max pr.val tg.val=tg.val := max_eq_right hdir
      have hmin:min pr.val tg.val=pr.val := min_eq_left hdir
      rw[hmax,hmin] at hgt;exact hgt
    have hprice_le:pr.val ≤ next.val:=hgn.2.2.1 rfl
    have hcross:=hgn.2.1
    simp only[Bool.not_true,if_true,a96,Bool.false_eq_true,if_false] at hcross
    have hexact:lq.val*(next.val-pr.val) ≤ calcU.val*B:=by
      have h1:=hcross.1
      have e1:(next.val-pr.val)*lq.val = lq.val*(next.val-pr.val):=Nat.mul_comm _ _
      omega
    have hnext_le:next.val ≤ tg.val :=
      a127 hdir hfixed_gt hexact
    refine⟨⟨hprice_le,hnext_le⟩,fun _ => ?_⟩;unfold NumB at hfc
    have hmax:max pr.val next.val=next.val:=max_eq_right hprice_le
    have hmin:min pr.val next.val=pr.val:=min_eq_left hprice_le
    rw[hmax,hmin] at hfc;exact a121 a22 hfc hexact
  ·
    simp only[Bool.false_eq_true,if_false,if_true] at hdir hadu hfc ⊢;unfold get_next_sqrt_price at hnext;simp only[if_true] at hnext
    have hgn:=a114 hprice hnext
    have hfixed_gt:calcU.val*(pr.val*tg.val) <
        lq.val*(pr.val-tg.val)*B:=by
      have hgt:=a131 (ei:=true)
        (num:=NumA pr tg lq) (den:=DenA pr tg)
        (calcv:=calcU.val) (adu:=adu)
        (by unfold DenA; exact Nat.mul_pos (by omega) (by omega)) hcalc_lt hadu (by
          have hval:(⟨BitVec.ofNat 64 calcU.val⟩:U64)=calcU:=by
            apply Std.UScalar.eq_of_val_eq;simp only[Std.UScalar.val]
            have hb:calcU.val < 2^64:=hcalc_lt
            simp[hb]
          rw[hval]; exact hlte)
      unfold NumA DenA at hgt
      have hmax:max pr.val tg.val=pr.val := max_eq_left hdir
      have hmin:min pr.val tg.val=tg.val := min_eq_right hdir
      rw[hmax,hmin] at hgt;exact hgt
    by_cases hamt0:calcU.val=0
    · have hnext_eq:=hgn.2.2.1 hamt0;refine⟨⟨by omega,by omega⟩,fun _ => ?_⟩;unfold NumA DenA at hfc;rw[hnext_eq] at hfc;simp at hfc;simp only[a96,if_true] at hfc
      have h1:=hfc.1
      simp at h1;omega
    · have hcross:=(hgn.2.2.2 hamt0).1;simp only[if_true] at hcross
      have hexact:=a129 (by omega) (by omega) hcross
      have htarget_le:tg.val ≤ next.val := a125 (by omega) hdir hfixed_gt hexact.2
      refine⟨⟨htarget_le,hexact.1⟩,fun _ => ?_⟩;unfold NumA DenA at hfc
      have hmax:max pr.val next.val=pr.val := max_eq_left hexact.1
      have hmin:min pr.val next.val=next.val := min_eq_right hexact.1
      rw[hmax,hmin] at hfc;exact a121 (Nat.mul_pos (by omega) (by omega)) hfc hexact.2
end B033
open B033 B030
theorem a134 {next:U128} {ai ao1 am:U64}
    {fr:U16} {s:SwapStepComputation}
    (h:(do
      let i3 ← lift (UScalar.cast .U128 ai)
      let i4 ← lift (UScalar.cast .U128 fr)
      let i5 ← lift (UScalar.cast .U128 fr)
      let i6 ← FEE_RATE_MUL_VALUE-i5
      let r5 ← checked_mul_div_round_up i3 i4 i6
      let cf5 ← branch r5
      match cf5 with
      | ControlFlow.Continue val5 => do
        let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
        let cf6 ← branch r6
        match cf6 with
        | ControlFlow.Continue val6 =>
          ok (RO { amount_in:=ai,amount_out:=ao1,next_price:=next,fee_amount:=val6 })
        | ControlFlow.Break residual =>
          from_residual SwapStepComputation ErrorCode.Insts.CoreConvertFromTryFromIntError residual
      | ControlFlow.Break residual =>
        from_residual SwapStepComputation (FromSame ErrorCode) residual)=Result.ok (RO s)) :
    s.next_price=next∧s.amount_in=ai∧s.amount_out.val ≤ ao1.val ∧
    a96 true (ai.val*fr.val) (1000000-fr.val) s.fee_amount.val:=by
  have hc:=@a120 ai ao1 am fr next s true true (by
    simp only[bind_ok,if_true];exact h)
  exact⟨hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.2.1 rfl⟩
theorem a135 {tg:U128} {af uf am:U64}
    {fr:U16} {s:SwapStepComputation}
    (h:(do
      let (ai,ao) ← ok (af,uf)
      let ao1 ← ok ao
      let i3 ← lift (UScalar.cast .U128 ai)
      let i4 ← lift (UScalar.cast .U128 fr)
      let i5 ← lift (UScalar.cast .U128 fr)
      let i6 ← FEE_RATE_MUL_VALUE-i5
      let r5 ← checked_mul_div_round_up i3 i4 i6
      let cf5 ← branch r5
      match cf5 with
      | ControlFlow.Continue val5 => do
        let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
        let cf6 ← branch r6
        match cf6 with
        | ControlFlow.Continue val6 =>
          ok (RO { amount_in:=ai,amount_out:=ao1,next_price:=tg,fee_amount:=val6 })
        | ControlFlow.Break residual =>
          from_residual SwapStepComputation ErrorCode.Insts.CoreConvertFromTryFromIntError residual
      | ControlFlow.Break residual =>
        from_residual SwapStepComputation (FromSame ErrorCode) residual)=Result.ok (RO s)) :
    ∃ ai ao:U64,
      ai=af∧ao=uf ∧
      s.next_price=tg∧s.amount_in=ai ∧
      s.amount_out.val ≤ ao.val ∧
      (a96 true (ai.val*fr.val) (1000000-fr.val) s.fee_amount.val ∨ (s.fee_amount.val=am.val-ai.val∧True)):=by
  obtain⟨⟨ai,ao⟩,hassign,h1⟩:=a9 h
  have h2:=a11 hassign
  injection h2 with h3 h4
  obtain⟨ao1,hcap,h5⟩:=a9 h1
  have hcap_eq:ao1=ao:=a11 hcap.symm
  have hf:=a134 (am:=am) h5
  rw[hcap_eq] at hf;exact⟨ai,ao,h3.symm,h4.symm,hf.1,hf.2.1,hf.2.2.1,Or.inl hf.2.2.2⟩
theorem a136 {next:U128} {af uf am:U64}
    {fr:U16} {s:SwapStepComputation}
    (h:(do
      let (ai,ao) ← ok (af,uf)
      let ao1 ← ok ao
      let fa ← am-ai
      ok (RO { amount_in:=ai,amount_out:=ao1,next_price:=next,fee_amount:=fa }:core.result.Result SwapStepComputation ErrorCode))=Result.ok (RO s)) :
    ∃ ai ao:U64,
      ai=af∧ao=uf ∧
      s.next_price=next∧s.amount_in=ai ∧
      s.amount_out.val ≤ ao.val ∧
      (a96 true (ai.val*fr.val) (1000000-fr.val) s.fee_amount.val ∨ (s.fee_amount.val=am.val-ai.val∧True)):=by
  obtain⟨⟨ai,ao⟩,hassign,h1⟩:=a9 h
  have h2:=a11 hassign
  injection h2 with h3 h4
  obtain⟨ao1,hcap,h5⟩:=a9 h1
  have hcap_eq:ao1=ao:=a11 hcap.symm
  obtain⟨fa,hfee,h6⟩:=a9 h5
  have hs:s=⟨ai,ao1,next,fa⟩:=by
    have h7:=a11 h6
    injection h7 with h8
    exact h8.symm
  subst hs
  have hfee_val:fa.val=am.val-ai.val:=by
    simp only[HSub.hSub,Std.UScalar.sub] at hfee
    by_cases hlt:am.val < ai.val
    · simp[hlt] at hfee
    · simp[hlt] at hfee;rw[← hfee];simp only[Std.UScalar.val];apply Nat.mod_eq_of_lt
      have hb:=am.hBounds
      simp at hb;show am.val-ai.val < 2^64;omega
  exact⟨ai,ao,h3.symm,h4.symm,rfl,rfl,by rw[hcap_eq],Or.inr ⟨hfee_val,trivial⟩⟩
theorem a137 {next:U128} {af uf am:U64}
    {fr:U16} {s:SwapStepComputation}
    (h:(do
      let (ai,ao) ← ok (uf,af)
      let ao1 ← if ao > am then ok am else ok ao
      let i3 ← lift (UScalar.cast .U128 ai)
      let i4 ← lift (UScalar.cast .U128 fr)
      let i5 ← lift (UScalar.cast .U128 fr)
      let i6 ← FEE_RATE_MUL_VALUE-i5
      let r5 ← checked_mul_div_round_up i3 i4 i6
      let cf5 ← branch r5
      match cf5 with
      | ControlFlow.Continue val5 => do
        let r6 ← U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val5
        let cf6 ← branch r6
        match cf6 with
        | ControlFlow.Continue val6 =>
          ok (RO { amount_in:=ai,amount_out:=ao1,next_price:=next,fee_amount:=val6 })
        | ControlFlow.Break residual =>
          from_residual SwapStepComputation ErrorCode.Insts.CoreConvertFromTryFromIntError residual
      | ControlFlow.Break residual =>
        from_residual SwapStepComputation (FromSame ErrorCode) residual)=Result.ok (RO s)) :
    ∃ ai ao:U64,
      ai=uf∧ao=af ∧
      s.next_price=next∧s.amount_in=ai ∧
      s.amount_out.val ≤ ao.val ∧
      s.amount_out.val ≤ am.val ∧
      (a96 true (ai.val*fr.val) (1000000-fr.val) s.fee_amount.val ∨ (s.fee_amount.val=am.val-ai.val∧False)):=by
  obtain⟨⟨ai,ao⟩,hassign,h1⟩:=a9 h
  have h2:=a11 hassign
  injection h2 with h3 h4
  obtain⟨ao1,hcap,h5⟩:=a9 h1
  have hf:=a134 (am:=am) h5
  have hcap_le:ao1.val ≤ af.val∧ao1.val ≤ am.val:=by
    by_cases hgt:ao > am
    · simp only[hgt,if_true] at hcap
      have hcap_eq:ao1=am:=a11 hcap.symm
      subst hcap_eq;constructor
      · rw[h4];exact le_of_lt hgt
      · exact le_refl _
    · simp only[hgt,if_false] at hcap
      have hcap_eq:ao1=ao:=a11 hcap.symm
      subst hcap_eq;constructor
      · rw[h4]
      · simp only[gt_iff_lt,not_lt] at hgt;exact hgt
  exact⟨ai,ao,h3.symm,h4.symm,hf.1,hf.2.1,
    le_trans hf.2.2.1 (by rw[← h4]; exact hcap_le.1),le_trans hf.2.2.1 hcap_le.2,Or.inl hf.2.2.2⟩
theorem orca_whirlpool_math.math.swap_math.compute_swap_rounds_for_pool
    (amount : Aeneas.Std.U64) (fee_rate : Aeneas.Std.U16)
    (liquidity price target : Aeneas.Std.U128) (exact_in a_to_b : Bool)
    (s : orca_whirlpool_math.math.swap_math.SwapStepComputation)
    (hprice : 4295048016 ≤ price.val ∧ price.val ≤ 79226673515401279992447579055)
    (htarget : 4295048016 ≤ target.val ∧ target.val ≤ 79226673515401279992447579055)
    (hdir : if a_to_b then target.val ≤ price.val else price.val ≤ target.val)
    (h : orca_whirlpool_math.math.swap_math.compute_swap amount fee_rate liquidity price target
      exact_in a_to_b = Aeneas.Std.Result.ok (.Ok s)) :
    let lo := min price.val s.next_price.val
    let hi := max price.val s.next_price.val
    (if a_to_b then target.val ≤ s.next_price.val ∧ s.next_price.val ≤ price.val
      else price.val ≤ s.next_price.val ∧ s.next_price.val ≤ target.val) ∧
    (if a_to_b then
      liquidity.val * (hi - lo) * 2 ^ 64 ≤ s.amount_in.val * hi * lo ∧
        s.amount_out.val * 2 ^ 64 ≤ liquidity.val * (hi - lo)
    else
      liquidity.val * (hi - lo) ≤ s.amount_in.val * 2 ^ 64 ∧
        s.amount_out.val * hi * lo ≤ liquidity.val * (hi - lo) * 2 ^ 64) ∧
    (if exact_in then s.amount_in.val + s.fee_amount.val ≤ amount.val
      else s.amount_out.val ≤ amount.val) ∧
    s.amount_in.val * fee_rate.val ≤ s.fee_amount.val * (1000000 - fee_rate.val) := by
  unfold compute_swap at h
  obtain⟨r,hr,h1⟩:=a9 h
  obtain⟨cf,hcf,h2⟩:=a9 h1
  rcases a110 hcf with ⟨adu,hr_eq,hcf_eq⟩|⟨e,hr_eq,hcf_eq⟩
  · subst hcf_eq
    have hadu:=a117 hr
    rw[hr_eq] at hadu;dsimp only at h2
    cases exact_in with
    | true =>
      simp only[if_true] at h2
      obtain⟨i,hi,h3⟩:=a9 h2
      have hi_val:i.val=amount.val:=by
        have hspec:(lift (UScalar.cast .U128 amount):Result U128) ⦃ z => z.val=amount.val ⦄:=by step*
        exact a10 (m:=lift (UScalar.cast .U128 amount)) (x:=i) hspec hi
      obtain⟨i1,hi1,h4⟩:=a9 h3
      have hi1_val:i1.val=fee_rate.val:=by
        have hspec:(lift (UScalar.cast .U128 fee_rate):Result U128) ⦃ z => z.val=fee_rate.val ⦄:=by step*
        exact a10 (m:=lift (UScalar.cast .U128 fee_rate)) (x:=i1) hspec hi1
      obtain⟨i2,hi2,h5⟩:=a9 h4
      have hfee_lt:fee_rate.val < 1000000:=by
        have hb:=fee_rate.hBounds
        simp at hb;omega
      have hi2_val:i2.val=1000000-fee_rate.val:=by
        have hspec:(FEE_RATE_MUL_VALUE-i1) ⦃ z => z.val=1000000-fee_rate.val ⦄:=by
          step*
          · simp[FEE_RATE_MUL_VALUE,hi1_val];omega
          · rw[z_post,hi1_val];simp[FEE_RATE_MUL_VALUE]
        exact a10 (m:=FEE_RATE_MUL_VALUE-i1) (x:=i2) hspec hi2
      obtain⟨r1,hr1,h6⟩:=a9 h5
      have hr1_post:=a10 (m:=checked_mul_div i i2 FEE_RATE_MUL_VALUE) (x:=r1) (a100 i i2 FEE_RATE_MUL_VALUE) hr1
      obtain⟨cf1,hcf1,h7⟩:=a9 h6
      rcases a110 hcf1 with ⟨val1,hr1_eq,hcf1_eq⟩|⟨e1,hr1_eq,hcf1_eq⟩
      · subst hcf1_eq;rw[hr1_eq] at hr1_post;dsimp only at hr1_post h7;rw[hi_val,hi2_val] at hr1_post;simp[FEE_RATE_MUL_VALUE] at hr1_post
        have hval1_le:val1.val ≤ amount.val:=by
          simp only[a96,Bool.false_eq_true,if_false] at hr1_post
          by_contra hc
          push_neg at hc
          have h1:amount.val*1000000 < val1.val*1000000:=(Nat.mul_lt_mul_right (by norm_num:0 < 1000000)).mpr hc
          have h2:amount.val*(1000000-fee_rate.val) ≤ amount.val*1000000:=Nat.mul_le_mul_left amount.val (by omega)
          omega
        obtain⟨r2,hr2,h8⟩:=a9 h7
        have hr2_post:=by
          have hspec:(U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val1) ⦃ r => match r with|core.result.Result.Ok v => v.val=val1.val|core.result.Result.Err _ => B ≤ val1.val ⦄:=by
            unfold U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from core.num.tryFromUScalar;step*
            all_goals simp_all [B,U64.max,U64.numBits] <;> omega
          exact a10 (m:=U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from val1) (x:=r2) hspec hr2
        obtain⟨cf2,hcf2,h9⟩:=a9 h8
        rcases a110 hcf2 with ⟨calcU,hr2_eq,hcf2_eq⟩|⟨e2,hr2_eq,hcf2_eq⟩
        · subst hcf2_eq;subst hr2_eq;dsimp only at hr2_post h9
          obtain⟨b,hb,h10⟩:=a9 h9
          by_cases hb_true:b=true
          · subst hb_true;simp only[if_true] at h10
            obtain⟨r3,hr3,h11⟩:=a9 h10
            obtain⟨cf_unfixed,hcf_unfixed,h12⟩:=a9 h11
            rcases a110 hcf_unfixed with ⟨unfixed,hr3_eq,hcf_eq_unfixed⟩|⟨e_unfixed,hr3_eq,hcf_eq_unfixed⟩
            · subst hcf_eq_unfixed;dsimp only at h12
              have hunfixed_cross:=a119 (by rw[hr3,hr3_eq])
              obtain⟨b1,hb1,h13⟩:=a9 h12
              cases adu with
              | Valid v =>
                simp only[AmountDeltaU64.exceeds_max] at hb1
                have hb1_eq:b1=false:=a11 hb1.symm
                subst hb1_eq;simp only[Bool.false_eq_true,if_false] at h13
                obtain⟨fixed,hvalue,h14⟩:=a9 h13
                simp only[AmountDeltaU64.value] at hvalue
                have hfixed_eq:fixed=v:=a11 hvalue.symm
                subst hfixed_eq
                have hfixed_cross:=hadu
                obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hfee⟩:=a135 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                exact a132 (calcv:=calcU.val) (by cases a_to_b <;> simp only[Bool.false_eq_true,if_false,if_true] at hdir ⊢ <;> omega) hfixed_cross hunfixed_cross (by simp only[if_true]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun hh => by simp at hh) (by rcases hfee with h|⟨h,-⟩; exact Or.inl h; exact Or.inr ⟨h,rfl⟩) (fun _ => by
                  rw[hid1];simp only[AmountDeltaU64.lte] at hb
                  have h2:=a11 hb
                  simp only[decide_eq_true_eq] at h2;exact h2) (fun _ => by rw[hr2_post]; exact hr1_post)
              | ExceedsMax e =>
                simp only[AmountDeltaU64.lte] at hb
                have h2:=a11 hb
                simp at h2
            · subst hcf_eq_unfixed;simp only[from_residual] at h12;exact absurd h12 (fun hh => a111 hh)
          · have hb_false:b=false:=by simp[hb_true]
            subst hb_false;simp only[Bool.false_eq_true,if_false] at h10
            obtain⟨r3,hr3,h11⟩:=a9 h10
            obtain⟨cf_next,hcf_next,h12⟩:=a9 h11
            rcases a110 hcf_next with ⟨next,hr3_eq,hcf_eq_next⟩|⟨e_next,hr3_eq,hcf_eq_next⟩
            · subst hcf_eq_next;dsimp only at h12
              have hnext_ok:get_next_sqrt_price price liquidity calcU true a_to_b=Result.ok (RO next):=by rw[hr3,hr3_eq]
              obtain⟨r4,hr4,h13⟩:=a9 h12
              obtain⟨cf_unfixed,hcf_unfixed,h14a⟩:=a9 h13
              rcases a110 hcf_unfixed with ⟨unfixed,hr4_eq,hcf_eq_unfixed⟩|⟨e_unfixed,hr4_eq,hcf_eq_unfixed⟩
              · subst hcf_eq_unfixed;dsimp only at h14a
                have hunfixed_cross:=a119 (by rw[hr4,hr4_eq])
                by_cases hnext_target:next=target
                · subst hnext_target;simp only[eq_self_iff_true,if_true] at h14a
                  obtain⟨b1,hb1,h13b⟩:=a9 h14a
                  cases adu with
                  | Valid v =>
                    simp only[AmountDeltaU64.exceeds_max] at hb1
                    have hb1_eq:b1=false:=a11 hb1.symm
                    subst hb1_eq;simp only[Bool.false_eq_true,if_false] at h13b
                    obtain⟨fixed,hvalue,h14⟩:=a9 h13b
                    simp only[AmountDeltaU64.value] at hvalue
                    have hfixed_eq:fixed=v:=a11 hvalue.symm
                    subst hfixed_eq
                    have hfixed_cross:=hadu
                    have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                    obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hfee⟩:=a135 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                    exact a132 (calcv:=calcU.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[if_true]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun hh => by simp at hh) (by rcases hfee with h|⟨h,-⟩; exact Or.inl h; exact Or.inr ⟨h,rfl⟩) (fun _ => by
                      rw[hid1];exact hnr.2 rfl) (fun _ => by rw[hr2_post]; exact hr1_post)
                  | ExceedsMax e =>
                    simp only[AmountDeltaU64.exceeds_max] at hb1
                    have hb1_eq:b1=true:=a11 hb1.symm
                    subst hb1_eq;simp only[if_true] at h13b
                    obtain⟨r5,hr5,h13c⟩:=a9 h13b
                    obtain⟨cf_fixed,hcf_fixed,h14⟩:=a9 h13c
                    rcases a110 hcf_fixed with ⟨fixed,hr5_eq,hcf_eq_fixed⟩|⟨e_fixed,hr5_eq,hcf_eq_fixed⟩
                    · subst hcf_eq_fixed;dsimp only at h14
                      have hfixed_cross:=a118 (by rw[hr5,hr5_eq])
                      have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                      obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hfee⟩:=a135 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                      exact a132 (calcv:=calcU.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[if_true]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun hh => by simp at hh) (by rcases hfee with h|⟨h,-⟩; exact Or.inl h; exact Or.inr ⟨h,rfl⟩) (fun _ => by
                        rw[hid1];exact hnr.2 rfl) (fun _ => by rw[hr2_post]; exact hr1_post)
                    · subst hcf_eq_fixed;simp only[from_residual] at h14;exact absurd h14 (fun hh => a111 hh)
                · simp only[hnext_target,if_false] at h14a
                  obtain⟨r5,hr5,h13c⟩:=a9 h14a
                  obtain⟨cf_fixed,hcf_fixed,h14⟩:=a9 h13c
                  rcases a110 hcf_fixed with ⟨fixed,hr5_eq,hcf_eq_fixed⟩|⟨e_fixed,hr5_eq,hcf_eq_fixed⟩
                  · subst hcf_eq_fixed;dsimp only at h14
                    have hfixed_cross:=a118 (by rw[hr5,hr5_eq])
                    have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                    obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hfee⟩:=a136 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                    exact a132 (calcv:=calcU.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[if_true]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun hh => by simp at hh) (by rcases hfee with h|⟨h,-⟩; exact Or.inl h; exact Or.inr ⟨h,rfl⟩) (fun _ => by
                      rw[hid1];exact hnr.2 rfl) (fun _ => by rw[hr2_post]; exact hr1_post)
                  · subst hcf_eq_fixed;simp only[from_residual] at h14;exact absurd h14 (fun hh => a111 hh)
              · subst hcf_eq_unfixed;simp only[from_residual] at h14a;exact absurd h14a (fun hh => a111 hh)
            · subst hcf_eq_next;simp only[from_residual] at h12;exact absurd h12 (fun hh => a111 hh)
        · subst hcf2_eq;subst hr2_eq;dsimp only at hr2_post
          have hb_amount:amount.val < B:=by
            have hb:=amount.hBounds
            simp[B] at hb;exact hb
          omega
      · subst hcf1_eq;rw[hr1_eq] at hr1_post;dsimp only at hr1_post;rw[hi_val,hi2_val] at hr1_post;simp[FEE_RATE_MUL_VALUE] at hr1_post
        have hb_amount:amount.val < B:=by
          have hb:=amount.hBounds
          simp[B] at hb;exact hb
        have hfactor:1000000-fee_rate.val < B:=by
          unfold B;omega
        have hlt:amount.val*(1000000-fee_rate.val) < B*B:=Nat.mul_lt_mul'' hb_amount hfactor
        omega
    | false =>
      simp only[Bool.false_eq_true,if_false] at h2
      obtain⟨b,hb,h3⟩:=a9 h2
      by_cases hb_true:b=true
      · subst hb_true;simp only[if_true] at h3
        obtain⟨r3,hr3,h11⟩:=a9 h3
        obtain⟨cf_unfixed,hcf_unfixed,h12⟩:=a9 h11
        rcases a110 hcf_unfixed with ⟨unfixed,hr3_eq,hcf_eq_unfixed⟩|⟨e_unfixed,hr3_eq,hcf_eq_unfixed⟩
        · subst hcf_eq_unfixed;dsimp only at h12
          have hunfixed_cross:=a119 (by rw[hr3,hr3_eq])
          obtain⟨b1,hb1,h13⟩:=a9 h12
          cases adu with
          | Valid v =>
            simp only[AmountDeltaU64.exceeds_max] at hb1
            have hb1_eq:b1=false:=a11 hb1.symm
            subst hb1_eq;simp only[Bool.false_eq_true,if_false] at h13
            obtain⟨fixed,hvalue,h14⟩:=a9 h13
            simp only[AmountDeltaU64.value] at hvalue
            have hfixed_eq:fixed=v:=a11 hvalue.symm
            subst hfixed_eq
            have hfixed_cross:=hadu
            obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hs_cap,hfee⟩:=a137 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
            exact a132 (calcv:=amount.val) (by cases a_to_b <;> simp only[Bool.false_eq_true,if_false,if_true] at hdir ⊢ <;> omega) hfixed_cross hunfixed_cross (by simp only[Bool.false_eq_true,if_false]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun _ => hs_cap) (by rcases hfee with h|⟨h,hfalse⟩; exact Or.inl h; exact hfalse.elim) (fun hh => by simp at hh) (fun hh => by simp at hh)
          | ExceedsMax e =>
            simp only[AmountDeltaU64.lte] at hb
            have h2:=a11 hb
            simp at h2
        · subst hcf_eq_unfixed;simp only[from_residual] at h12;exact absurd h12 (fun hh => a111 hh)
      · have hb_false:b=false:=by simp[hb_true]
        subst hb_false;simp only[Bool.false_eq_true,if_false] at h3
        obtain⟨r3,hr3,h11⟩:=a9 h3
        obtain⟨cf_next,hcf_next,h12⟩:=a9 h11
        rcases a110 hcf_next with ⟨next,hr3_eq,hcf_eq_next⟩|⟨e_next,hr3_eq,hcf_eq_next⟩
        · subst hcf_eq_next;dsimp only at h12
          have hnext_ok:get_next_sqrt_price price liquidity amount false a_to_b=Result.ok (RO next):=by rw[hr3,hr3_eq]
          obtain⟨r4,hr4,h13⟩:=a9 h12
          obtain⟨cf_unfixed,hcf_unfixed,h14a⟩:=a9 h13
          rcases a110 hcf_unfixed with ⟨unfixed,hr4_eq,hcf_eq_unfixed⟩|⟨e_unfixed,hr4_eq,hcf_eq_unfixed⟩
          · subst hcf_eq_unfixed;dsimp only at h14a
            have hunfixed_cross:=a119 (by rw[hr4,hr4_eq])
            by_cases hnext_target:next=target
            · subst hnext_target;simp only[eq_self_iff_true,if_true] at h14a
              obtain⟨b1,hb1,h13b⟩:=a9 h14a
              cases adu with
              | Valid v =>
                simp only[AmountDeltaU64.exceeds_max] at hb1
                have hb1_eq:b1=false:=a11 hb1.symm
                subst hb1_eq;simp only[Bool.false_eq_true,if_false] at h13b
                obtain⟨fixed,hvalue,h14⟩:=a9 h13b
                simp only[AmountDeltaU64.value] at hvalue
                have hfixed_eq:fixed=v:=a11 hvalue.symm
                subst hfixed_eq
                have hfixed_cross:=hadu
                have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hs_cap,hfee⟩:=a137 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                exact a132 (calcv:=amount.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[Bool.false_eq_true,if_false]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun _ => hs_cap) (by rcases hfee with h|⟨h,hfalse⟩; exact Or.inl h; exact hfalse.elim) (fun hh => by simp at hh) (fun hh => by simp at hh)
              | ExceedsMax e =>
                simp only[AmountDeltaU64.exceeds_max] at hb1
                have hb1_eq:b1=true:=a11 hb1.symm
                subst hb1_eq;simp only[if_true] at h13b
                obtain⟨r5,hr5,h13c⟩:=a9 h13b
                obtain⟨cf_fixed,hcf_fixed,h14⟩:=a9 h13c
                rcases a110 hcf_fixed with ⟨fixed,hr5_eq,hcf_eq_fixed⟩|⟨e_fixed,hr5_eq,hcf_eq_fixed⟩
                · subst hcf_eq_fixed;dsimp only at h14
                  have hfixed_cross:=a118 (by rw[hr5,hr5_eq])
                  have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                  obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hs_cap,hfee⟩:=a137 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                  exact a132 (calcv:=amount.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[Bool.false_eq_true,if_false]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun _ => hs_cap) (by rcases hfee with h|⟨h,hfalse⟩; exact Or.inl h; exact hfalse.elim) (fun hh => by simp at hh) (fun hh => by simp at hh)
                · subst hcf_eq_fixed;simp only[from_residual] at h14;exact absurd h14 (fun hh => a111 hh)
            · simp only[hnext_target,if_false] at h14a
              obtain⟨r5,hr5,h13c⟩:=a9 h14a
              obtain⟨cf_fixed,hcf_fixed,h14⟩:=a9 h13c
              rcases a110 hcf_fixed with ⟨fixed,hr5_eq,hcf_eq_fixed⟩|⟨e_fixed,hr5_eq,hcf_eq_fixed⟩
              · subst hcf_eq_fixed;dsimp only at h14
                have hfixed_cross:=a118 (by rw[hr5,hr5_eq])
                have hnr:=a133 (am:=amount) hprice htarget hdir hadu hb hfixed_cross hnext_ok
                obtain⟨amount_in,amount_out,hid1,hid2,hs_next,hs_in,hs_out,hs_cap,hfee⟩:=a137 (af:=fixed) (uf:=unfixed) (am:=amount) (fr:=fee_rate) (s:=s) h14
                exact a132 (calcv:=amount.val) hnr.1 hfixed_cross hunfixed_cross (by simp only[Bool.false_eq_true,if_false]; exact⟨hid1,hid2⟩) hs_next hs_in hs_out (fun _ => hs_cap) (by rcases hfee with h|⟨h,hfalse⟩; exact Or.inl h; exact hfalse.elim) (fun hh => by simp at hh) (fun hh => by simp at hh)
              · subst hcf_eq_fixed;simp only[from_residual] at h14;exact absurd h14 (fun hh => a111 hh)
          · subst hcf_eq_unfixed;simp only[from_residual] at h14a;exact absurd h14a (fun hh => a111 hh)
        · subst hcf_eq_next;simp only[from_residual] at h12;exact absurd h12 (fun hh => a111 hh)
  · subst hcf_eq;simp only[from_residual] at h2;exact absurd h2 (fun hh => a111 hh)
