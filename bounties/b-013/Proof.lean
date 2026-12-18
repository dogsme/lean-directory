import FoundraSpendQuota
import LeanSVM.Verify.Footprint

open LeanSVM LeanSVM.Verify

namespace B013

open Foundra.SpendQuota

private theorem add_toNat {a b : UInt64} (h : a.toNat + b.toNat < 2 ^ 64) :
    (a + b).toNat = a.toNat + b.toNat :=
  u64_add_toNat_noWrap h

private theorem writeFrame (quota : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64)
    (off v : UInt64) (hoff : off.toNat + 8 ≤ 72) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (AccountView.writeDataU64 quota off v) := by
  have hstart : (quota + (ABI.accDataOffset + off)).toNat
      = (AccountView.dataPtr quota).toNat + off.toNat := by
    have h1 : quota + (ABI.accDataOffset + off) = AccountView.dataPtr quota + off := by
      unfold AccountView.dataPtr
      rw [UInt64.add_assoc]
    rw [h1, add_toNat (by omega)]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.writeDataU64 quota off v (by rw [hstart]; omega))
  unfold inSpan at hx ⊢
  rw [hstart] at hx
  have h8 : (8 : UInt64).toNat = 8 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  rw [h8] at hx
  rw [h72]
  omega

private theorem copyFrame (quota authority : AccountView)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (pubkeyCopy (AccountView.dataPtr quota + authorityOffset)
        (AccountView.keyPtr authority)) := by
  have hstart : (AccountView.dataPtr quota + authorityOffset).toNat
      = (AccountView.dataPtr quota).toNat + 8 := by
    have h8 : (authorityOffset).toNat = 8 := rfl
    rw [add_toNat (by rw [h8]; omega), h8]
  refine WritesWithin.weaken (fun x hx => ?_)
    (WritesWithin.pubkeyCopy _ _ (by rw [hstart]; omega))
  unfold inSpan at hx ⊢
  rw [hstart] at hx
  have h32 : (32 : UInt64).toNat = 32 := rfl
  have h72 : (72 : UInt64).toNat = 72 := rfl
  rw [h32] at hx
  rw [h72]
  omega

private theorem pureFrame {α : Type} {m : SolanaM α} (quota : AccountView)
    (hp : PureM m) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72) m :=
  WritesWithin.of_pureM_any _ hp

private theorem initializeFrame (quota authority : AccountView) (budget perRequest : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine WritesWithin.bind (pureFrame quota (PureM.requireSigner quota)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota 0)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.require _ _)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.require _ _)) fun _ => ?_
  refine WritesWithin.bind (copyFrame quota authority fits) fun _ => ?_
  refine WritesWithin.bind (writeFrame quota fits budgetOffset budget (by decide)) fun _ => ?_
  refine WritesWithin.bind (writeFrame quota fits perRequestOffset perRequest (by decide)) fun _ => ?_
  refine WritesWithin.bind (writeFrame quota fits reservedOffset 0 (by decide)) fun _ => ?_
  refine WritesWithin.bind (writeFrame quota fits sequenceOffset 1 (by decide)) fun _ => ?_
  exact writeFrame quota fits 0 1 (by decide)

private theorem reserveFrame (quota authority : AccountView) (sequence amount : UInt64)
    (fits : (AccountView.dataPtr quota).toNat + 72 ≤ 2 ^ 64) :
    WritesWithin (inSpan (AccountView.dataPtr quota) 72)
      (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota 0)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.require _ _)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.requireKeyEq _ _ _)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota budgetOffset)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota perRequestOffset)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota reservedOffset)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota (PureM.readDataU64 quota sequenceOffset)) fun _ => ?_
  refine WritesWithin.bind (pureFrame quota ?_) fun ⟨total, following⟩ => ?_
  · intro s a s' h
    obtain ⟨t, f⟩ := a
    exact (successfulReservation _ _ _ _ _ _ t f s s' h).2.2.2.2.2.2.2
  · refine WritesWithin.bind (writeFrame quota fits reservedOffset total (by decide)) fun _ => ?_
    exact writeFrame quota fits sequenceOffset following (by decide)

private theorem parse2_quota (input : Ptr) (quota authority : AccountView)
    (ix : ByteSlice) (programId : Ptr) (s s' : SvmState)
    (h : Input.parse2 input s = .ok (quota, authority, ix, programId) s') :
    quota = Input.firstAccount input ∧ s' = s := by
  have hs : s' = s := PureM.parse2 input s _ s' h
  unfold Input.parse2 at h
  obtain ⟨n, s1, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨_, s2, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨acc1, s3, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨after1, s4, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨after, s5, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  obtain ⟨ixLen, s6, -, h⟩ := (bind_ok_iff _ _ _ _ _).mp h
  cases h
  exact ⟨rfl, hs⟩

private def NoZeroErr {α : Type} (m : SolanaM α) : Prop :=
  ∀ s c s', m s = .err c s' → c ≠ 0

private theorem nz_bind {α β : Type} {m : SolanaM α} {f : α → SolanaM β}
    (hm : NoZeroErr m) (hf : ∀ a, NoZeroErr (f a)) : NoZeroErr (m >>= f) := by
  intro s c s' h
  change SolanaM.bind m f s = .err c s' at h
  unfold SolanaM.bind at h
  cases hm_eq : m s with
  | err c1 s1 =>
    rw [hm_eq] at h
    cases h
    exact hm s c s' hm_eq
  | ok a s1 =>
    rw [hm_eq] at h
    exact hf a s1 c s' h

private theorem nz_pure {α : Type} (a : α) : NoZeroErr (Pure.pure a : SolanaM α) := by
  intro s c s' h
  cases h

private theorem nz_fail {α : Type} {code : UInt64} (hcode : code ≠ 0) :
    NoZeroErr (SolanaM.fail code : SolanaM α) := by
  intro s c s' h
  cases h
  exact hcode

private theorem nz_require {cond : Bool} {code : UInt64} (hcode : code ≠ 0) :
    NoZeroErr (SolanaM.require cond code) := by
  unfold SolanaM.require
  cases cond
  · exact nz_fail hcode
  · exact nz_pure ()

private theorem nz_cond {α : Type} (b : Bool) {t e : SolanaM α}
    (ht : NoZeroErr t) (he : NoZeroErr e) : NoZeroErr (if b then t else e) := by
  cases b
  · exact he
  · exact ht

private theorem nz_ite {α : Type} (c : Prop) [Decidable c] {t e : SolanaM α}
    (ht : NoZeroErr t) (he : NoZeroErr e) : NoZeroErr (if c then t else e) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]
    exact ht
  · simp only [hc, ↓reduceIte]
    exact he

private theorem nz_rawLoadU8 (ptr : Ptr) : NoZeroErr (rawLoadU8 ptr) := by
  intro s c s' h
  cases h

private theorem nz_rawLoadU64 (ptr : Ptr) : NoZeroErr (rawLoadU64 ptr) := by
  intro s c s' h
  cases h

private theorem nz_rawStoreU64 (ptr v : UInt64) : NoZeroErr (rawStoreU64 ptr v) := by
  intro s c s' h
  cases h

private theorem nz_isSigner (acc : AccountView) : NoZeroErr (AccountView.isSigner acc) :=
  nz_bind (nz_rawLoadU8 _) fun _ => nz_pure _

private theorem nz_isWritable (acc : AccountView) : NoZeroErr (AccountView.isWritable acc) :=
  nz_bind (nz_rawLoadU8 _) fun _ => nz_pure _

private theorem nz_requireSigner (acc : AccountView) :
    NoZeroErr (AccountView.requireSigner acc) :=
  nz_bind (nz_isSigner acc) fun _ => nz_require (by decide)

private theorem nz_requireWritable (acc : AccountView) :
    NoZeroErr (AccountView.requireWritable acc) :=
  nz_bind (nz_isWritable acc) fun _ => nz_require (by decide)

private theorem nz_requireNonDup (acc : AccountView) :
    NoZeroErr (AccountView.requireNonDup acc) := by
  unfold AccountView.requireNonDup
  exact nz_bind (nz_rawLoadU8 _) fun _ => nz_require (by decide)

private theorem nz_pubkeyEq (p1 p2 : Ptr) : NoZeroErr (pubkeyEq p1 p2) := by
  unfold pubkeyEq
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_cond _ (nz_pure _) ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_cond _ (nz_pure _) ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_cond _ (nz_pure _) ?_
  exact nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => nz_pure _

private theorem nz_requireKeyEq (p1 p2 : Ptr) (err : UInt64) (herr : err ≠ 0) :
    NoZeroErr (requireKeyEq p1 p2 err) :=
  nz_bind (nz_pubkeyEq p1 p2) fun _ => nz_require herr

private theorem nz_pubkeyCopy (dst src : Ptr) : NoZeroErr (pubkeyCopy dst src) := by
  unfold pubkeyCopy
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ => ?_
  exact nz_bind (nz_rawLoadU64 _) fun _ => nz_rawStoreU64 _ _

private theorem nz_nextCursor (acc : AccountView) : NoZeroErr (AccountView.nextCursor acc) := by
  unfold AccountView.nextCursor
  refine nz_bind (nz_rawLoadU8 _) fun _ => ?_
  exact nz_cond _ (nz_bind (nz_rawLoadU64 _) fun _ => nz_pure _) (nz_pure _)

private theorem nz_skipAccounts (cursor : Ptr) (rem : UInt64) :
    NoZeroErr (Input.skipAccounts cursor rem) := by
  suffices ∀ n : Nat, ∀ (r : UInt64) (c : Ptr), r.toNat = n →
      NoZeroErr (Input.skipAccounts c r) from this rem.toNat rem cursor rfl
  intro n
  induction n with
  | zero =>
    intro r c hr
    have hr0 : r = 0 := UInt64.toNat_inj.mp hr
    rw [hr0]
    unfold Input.skipAccounts
    simp only [↓reduceDIte]
    exact nz_pure _
  | succ k ih =>
    intro r c hr
    have hne : r ≠ 0 := fun h0 => by subst h0; simp at hr
    unfold Input.skipAccounts
    simp only [hne, ↓reduceDIte]
    refine nz_bind (nz_nextCursor c) fun next => ?_
    have h1 : (1 : UInt64).toNat = 1 := rfl
    have hrsub : (r - 1).toNat = k := by
      rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (by omega)), h1]
      omega
    exact ih (r - 1) next hrsub

private theorem nz_parse2 (input : Ptr) : NoZeroErr (Input.parse2 input) := by
  unfold Input.parse2 Input.numAccounts
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ => ?_
  refine nz_bind (nz_nextCursor _) fun _ => nz_bind (nz_nextCursor _) fun _ => ?_
  exact nz_bind (nz_skipAccounts _ _) fun _ =>
    nz_bind (nz_rawLoadU64 _) fun _ => nz_pure _

private theorem nz_reserve (budget perRequest reserved expected sequence amount : UInt64) :
    NoZeroErr (reserve budget perRequest reserved expected sequence amount) := by
  unfold reserve
  refine nz_ite _ (nz_fail (by decide)) ?_
  refine nz_ite _ (nz_fail (by decide)) ?_
  refine nz_ite _ (nz_fail (by decide)) ?_
  exact nz_ite _ (nz_fail (by decide)) (nz_pure _)

private theorem nz_initialize (quota authority : AccountView) (budget perRequest : UInt64) :
    NoZeroErr (initializeQuota quota authority budget perRequest) := by
  unfold initializeQuota
  refine nz_bind (nz_requireSigner quota) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ => ?_
  refine nz_bind (nz_require (by decide)) fun _ => nz_bind (nz_pubkeyCopy _ _) fun _ => ?_
  refine nz_bind (nz_rawStoreU64 _ _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ => ?_
  refine nz_bind (nz_rawStoreU64 _ _) fun _ => nz_bind (nz_rawStoreU64 _ _) fun _ => ?_
  exact nz_rawStoreU64 _ _

private theorem nz_reserveQuota (quota authority : AccountView) (sequence amount : UInt64) :
    NoZeroErr (reserveQuota quota authority sequence amount) := by
  unfold reserveQuota
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ => ?_
  refine nz_bind (nz_requireKeyEq _ _ _ (by decide)) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_bind (nz_reserve _ _ _ _ _ _) fun _ => ?_
  exact nz_bind (nz_rawStoreU64 _ _) fun _ => nz_rawStoreU64 _ _

private theorem nz_entrypoint (input : Ptr) : NoZeroErr (entrypoint input) := by
  unfold entrypoint Input.numAccounts
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_require (by decide)) fun _ => ?_
  refine nz_bind (nz_parse2 input) fun ⟨quota, authority, ix, programId⟩ => ?_
  refine nz_bind (nz_require (by decide)) fun _ => nz_bind (nz_requireNonDup quota) fun _ => ?_
  refine nz_bind (nz_requireNonDup authority) fun _ => nz_bind (nz_requireWritable quota) fun _ => ?_
  refine nz_bind (nz_requireSigner authority) fun _ => ?_
  refine nz_bind (nz_requireKeyEq _ _ _ (by decide)) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_bind (nz_require (by decide)) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_bind (nz_rawLoadU64 _) fun _ => nz_bind (nz_rawLoadU64 _) fun _ => ?_
  refine nz_cond _ (nz_initialize quota authority _ _) ?_
  exact nz_cond _ (nz_reserveQuota quota authority _ _) (nz_fail (by decide))

end B013

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_writes_only_quota_data (input : Ptr) (state result : SvmState)
    (fits : (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ 2 ^ 64)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result))
    (addr : UInt64)
    (outside : addr.toNat < (AccountView.dataPtr (Input.firstAccount input)).toNat ∨
      (AccountView.dataPtr (Input.firstAccount input)).toNat + 72 ≤ addr.toNat) :
    result.readU8 addr = state.readU8 addr := by
  have hok : Foundra.SpendQuota.entrypoint input state = .ok () result := by
    unfold SolanaM.runEntry at accepted
    cases h : Foundra.SpendQuota.entrypoint input state with
    | err c s' =>
      simp only [h] at accepted
      obtain ⟨hc, hs'⟩ := accepted
      exact absurd rfl (B013.nz_entrypoint input state 0 result h)
    | ok u s' =>
      simp only [h] at accepted
      obtain ⟨-, rfl⟩ := accepted
      obtain rfl : u = () := Subsingleton.elim _ _
      rfl
  unfold Foundra.SpendQuota.entrypoint at hok
  obtain ⟨count, s1, h1, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s2, h2, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨⟨quota, authority, ix, programId⟩, s3, h3, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s4, h4, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s5, h5, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s6, h6, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s7, h7, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s8, h8, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s9, h9, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨size, s10, h10, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨_, s11, h11, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨operation, s12, h12, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨first, s13, h13, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  obtain ⟨second, s14, h14, hok⟩ := (bind_ok_iff _ _ _ _ _).mp hok
  have hs1 : s1 = state := PureM.numAccounts input state count s1 h1
  have hs2 : s2 = s1 := PureM.require _ _ s1 () s2 h2
  obtain ⟨hquota, hs3⟩ := B013.parse2_quota input quota authority ix programId s2 s3 h3
  have hs4 : s4 = s3 := PureM.require _ _ s3 () s4 h4
  have hs5 : s5 = s4 := PureM.requireNonDup quota _ s4 () s5 h5
  have hs6 : s6 = s5 := PureM.requireNonDup authority _ s5 () s6 h6
  have hs7 : s7 = s6 := PureM.requireWritable quota _ s6 () s7 h7
  have hs8 : s8 = s7 := PureM.requireSigner authority _ s7 () s8 h8
  have hs9 : s9 = s8 := PureM.requireKeyEq _ _ _ s8 () s9 h9
  have hs10 : s10 = s9 := PureM.dataLen quota s9 size s10 h10
  have hs11 : s11 = s10 := PureM.require _ _ s10 () s11 h11
  have hs12 : s12 = s11 := PureM.loadU64 _ _ s11 operation s12 h12
  have hs13 : s13 = s12 := PureM.loadU64 _ _ s12 first s13 h13
  have hs14 : s14 = s13 := PureM.loadU64 _ _ s13 second s14 h14
  have hs14state : s14 = state := by
    rw [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2, hs1]
  subst hquota
  rw [hs14state] at hok
  have hnot : ¬ inSpan (AccountView.dataPtr (Input.firstAccount input)) 72 addr := by
    unfold inSpan
    have h72 : (72 : UInt64).toNat = 72 := rfl
    rw [h72]
    omega
  by_cases hop1 : operation == 1
  · simp only [hop1, ↓reduceIte] at hok
    exact (B013.initializeFrame _ authority first second fits) state () result hok addr hnot
  · by_cases hop2 : operation == 2
    · simp only [hop1, hop2] at hok
      exact (B013.reserveFrame _ authority first second fits) state () result hok addr hnot
    · simp only [hop1, hop2] at hok
      cases hok
