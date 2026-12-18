import Geppetto

set_option maxHeartbeats 1000000

open LeanSVM in
theorem Geppetto.Verify.close_exact (target recipient : AccountView) (s s' : SvmState)
    (htgt : target ≤ 0xFFFFFFFFFFFFFF00)
    (hrec : recipient + ABI.accLamportsOffset ≤ 0xFFFFFFFFFFFFFFF7)
    (hdisj : recipient + ABI.accLamportsOffset + 8 ≤ target + ABI.accOwnerOffset ∨
      target + ABI.accDataOffset + 8 ≤ recipient + ABI.accLamportsOffset)
    (h : Geppetto.AccountView.close target recipient s = .ok () s') :
    s'.readU64 (target + ABI.accLamportsOffset) = 0 ∧
    s'.readU64 (recipient + ABI.accLamportsOffset) =
      s.readU64 (recipient + ABI.accLamportsOffset) + s.readU64 (target + ABI.accLamportsOffset) ∧
    s'.readU64 (target + ABI.accDataLenOffset) = 0 ∧
    ∀ k : UInt64, k < 32 → s'.mem (target + ABI.accOwnerOffset + k) = 0 := by
  -- toNat arithmetic setup
  have tn : ∀ (a c : UInt64), a.toNat + c.toNat < 2 ^ 64 →
      (a + c).toNat = a.toNat + c.toNat := fun a c hlt => by
    rw [UInt64.toNat_add, Nat.mod_eq_of_lt hlt]
  have l8 : (8 : UInt64).toNat = 8 := rfl
  have l16 : (16 : UInt64).toNat = 16 := rfl
  have l24 : (24 : UInt64).toNat = 24 := rfl
  have l32 : (32 : UInt64).toNat = 32 := rfl
  have l40 : (40 : UInt64).toNat = 40 := rfl
  have l72 : (72 : UInt64).toNat = 72 := rfl
  have l80 : (80 : UInt64).toNat = 80 := rfl
  have l88 : (88 : UInt64).toNat = 88 := rfl
  have lbig1 : (0xFFFFFFFFFFFFFF00 : UInt64).toNat = 18446744073709551360 := rfl
  have lbig2 : (0xFFFFFFFFFFFFFFF7 : UInt64).toNat = 18446744073709551607 := rfl
  have hrec' : recipient + 72 ≤ 0xFFFFFFFFFFFFFFF7 := hrec
  have hdisj' : recipient + 72 + 8 ≤ target + 40 ∨ target + 88 + 8 ≤ recipient + 72 := hdisj
  have htN : target.toNat + 256 ≤ 2 ^ 64 := by
    have h1 := UInt64.le_iff_toNat_le.mp htgt
    omega
  have hrN : (recipient + 72).toNat + 9 ≤ 2 ^ 64 := by
    have h1 := UInt64.le_iff_toNat_le.mp hrec'
    omega
  have e40 : (target + 40).toNat = target.toNat + 40 := tn target 40 (by omega)
  have e72 : (target + 72).toNat = target.toNat + 72 := tn target 72 (by omega)
  have e80 : (target + 80).toNat = target.toNat + 80 := tn target 80 (by omega)
  have e88 : (target + 88).toNat = target.toNat + 88 := tn target 88 (by omega)
  have e88' : (target + ABI.accDataOffset).toNat = target.toNat + 88 := e88
  have e408 : (target + 40 + 8).toNat = target.toNat + 48 := by
    rw [tn (target + 40) 8 (by rw [e40]; omega), e40]; omega
  have e4016 : (target + 40 + 16).toNat = target.toNat + 56 := by
    rw [tn (target + 40) 16 (by rw [e40]; omega), e40]; omega
  have e4024 : (target + 40 + 24).toNat = target.toNat + 64 := by
    rw [tn (target + 40) 24 (by rw [e40]; omega), e40]; omega
  have hdisjN : (recipient + 72).toNat + 8 ≤ target.toNat + 40 ∨
      target.toNat + 96 ≤ (recipient + 72).toNat := by
    rcases hdisj' with hd | hd
    · left
      have h1 := UInt64.le_iff_toNat_le.mp hd
      rw [tn (recipient + 72) 8 (by omega)] at h1
      omega
    · right
      have h1 := UInt64.le_iff_toNat_le.mp hd
      have e96 : (target + 88 + 8).toNat = target.toNat + 96 := by
        rw [tn (target + 88) 8 (by rw [e88]; omega), e88]; omega
      rw [e96] at h1
      omega
  -- read-over-write / mem helpers in toNat form
  have rd : ∀ (st : SvmState) (a b v : UInt64),
      a.toNat + 8 < 2 ^ 64 → b.toNat + 8 < 2 ^ 64 →
      (a.toNat + 8 ≤ b.toNat ∨ b.toNat + 8 ≤ a.toNat) →
      (st.writeU64 a v).readU64 b = st.readU64 b := by
    intro st a b v ha hb hdis
    apply SvmState.readU64_writeU64_disjoint
    · rcases hdis with hd | hd
      · left; apply UInt64.le_iff_toNat_le.mpr
        rw [tn a 8 (by omega)]; omega
      · right; apply UInt64.le_iff_toNat_le.mpr
        rw [tn b 8 (by omega)]; omega
    · apply UInt64.le_iff_toNat_le.mpr; omega
    · apply UInt64.le_iff_toNat_le.mpr; omega
  have mo : ∀ (st : SvmState) (a x v : UInt64),
      a.toNat + 8 < 2 ^ 64 → (x.toNat < a.toNat ∨ a.toNat + 8 ≤ x.toNat) →
      (st.writeU64 a v).mem x = st.mem x := by
    intro st a x v ha hout
    apply SvmState.mem_writeU64_outside
    · apply UInt64.le_iff_toNat_le.mpr; omega
    · rcases hout with hd | hd
      · left; exact UInt64.lt_iff_toNat_lt.mpr hd
      · right; apply UInt64.le_iff_toNat_le.mpr
        rw [tn a 8 (by omega)]; omega
  have mz : ∀ (st : SvmState) (a x : UInt64),
      a.toNat + 8 < 2 ^ 64 → a.toNat ≤ x.toNat → x.toNat < a.toNat + 8 →
      (st.writeU64 a 0).mem x = 0 := fun st a x h1 h2 h3 =>
    LeanSVM.CPI.mem_writeU64_zero_inside st a x h1 h2 h3
  -- final five stores: data_len, then the four owner words
  have finish : ∀ u : SvmState,
      u.readU64 (target + 72) = 0 →
      u.readU64 (recipient + 72) =
        s.readU64 (recipient + 72) + s.readU64 (target + 72) →
      (((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0).readU64 (target + 72) = 0 ∧
      (((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0).readU64 (recipient + 72) =
        s.readU64 (recipient + 72) + s.readU64 (target + 72) ∧
      (((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0).readU64 (target + 80) = 0 ∧
      ∀ k : UInt64, k < 32 → (((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0).writeU64 (target + 40 + 24) 0).mem (target + 40 + k) = 0 := by
    intro u hu72 huR
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [rd _ (target + 40 + 24) (target + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 16) (target + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 8) (target + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40) (target + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 80) (target + 72) 0 (by omega) (by omega) (by omega)]
      exact hu72
    · rw [rd _ (target + 40 + 24) (recipient + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 16) (recipient + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 8) (recipient + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40) (recipient + 72) 0 (by omega) (by omega) (by omega),
        rd _ (target + 80) (recipient + 72) 0 (by omega) (by omega) (by omega)]
      exact huR
    · rw [rd _ (target + 40 + 24) (target + 80) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 16) (target + 80) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40 + 8) (target + 80) 0 (by omega) (by omega) (by omega),
        rd _ (target + 40) (target + 80) 0 (by omega) (by omega) (by omega)]
      exact SvmState.readU64_writeU64_same u (target + 80) 0
    · intro k hk
      have hkN : k.toNat < 32 := UInt64.lt_iff_toNat_lt.mp hk
      have ex : (target + 40 + k).toNat = target.toNat + 40 + k.toNat := by
        rw [tn (target + 40) k (by rw [e40]; omega), e40]
      by_cases h8 : k.toNat < 8
      · exact (mo ((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) (target + 40 + 24) (target + 40 + k) 0 (by omega) (by omega)).trans
          ((mo (((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0) (target + 40 + 16) (target + 40 + k) 0 (by omega) (by omega)).trans
          ((mo ((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0) (target + 40 + 8) (target + 40 + k) 0 (by omega) (by omega)).trans
          (mz (u.writeU64 (target + 80) 0) (target + 40) (target + 40 + k) (by omega) (by omega) (by omega))))
      · by_cases h16 : k.toNat < 16
        · exact (mo ((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) (target + 40 + 24) (target + 40 + k) 0 (by omega) (by omega)).trans
            ((mo (((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0) (target + 40 + 16) (target + 40 + k) 0 (by omega) (by omega)).trans
            (mz ((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0) (target + 40 + 8) (target + 40 + k) (by omega) (by omega) (by omega)))
        · by_cases h24 : k.toNat < 24
          · exact (mo ((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) (target + 40 + 24) (target + 40 + k) 0 (by omega) (by omega)).trans
              (mz (((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0) (target + 40 + 16) (target + 40 + k) (by omega) (by omega) (by omega))
          · exact mz ((((u.writeU64 (target + 80) 0).writeU64 (target + 40) 0).writeU64 (target + 40 + 8) 0).writeU64 (target + 40 + 16) 0) (target + 40 + 24) (target + 40 + k) (by omega) (by omega) (by omega)
  -- unfold close up to the stores
  unfold Geppetto.AccountView.close at h
  dsimp only [bind, SolanaM.bind] at h
  cases hw1 : Geppetto.AccountView.requireWritable target Geppetto.ProgramError.invalidAccountData s with
  | err _ _ => rw [hw1] at h; cases h
  | ok _ sw1 =>
    rw [hw1] at h; dsimp only at h
    rcases (LeanSVM.Verify.requireWritable_ok_iff target _ s sw1).mp hw1 with ⟨_, hsw1⟩
    rw [hsw1] at h
    cases hw2 : Geppetto.AccountView.requireWritable recipient Geppetto.ProgramError.invalidAccountData s with
    | err _ _ => rw [hw2] at h; cases h
    | ok _ sw2 =>
      rw [hw2] at h; dsimp only at h
      rcases (LeanSVM.Verify.requireWritable_ok_iff recipient _ s sw2).mp hw2 with ⟨_, hsw2⟩
      rw [hsw2] at h
      cases hsame : pubkeyEq (LeanSVM.AccountView.keyPtr target) (LeanSVM.AccountView.keyPtr recipient) s with
      | err _ _ => rw [hsame] at h; cases h
      | ok isSame ss =>
        rw [hsame] at h; dsimp only at h
        have hsp := (LeanSVM.Verify.pubkeyEq_ok_iff _ _ isSame s ss).mp hsame
        rw [hsp.2] at h
        cases isSame
        · unfold SolanaM.require at h; simp [SolanaM.pure] at h
          unfold LeanSVM.AccountView.lamports LeanSVM.rawLoadU64 at h
          dsimp only at h
          cases hadd : checkedAdd64 (s.readU64 (recipient + ABI.accLamportsOffset))
              (s.readU64 (target + ABI.accLamportsOffset)) s with
          | err _ _ => rw [hadd] at h; cases h
          | ok newRec sadd =>
            rw [hadd] at h; dsimp only at h
            rcases (LeanSVM.Verify.checkedAdd64_ok_iff _ _ newRec s sadd).mp hadd with
              ⟨_, rfl, _, rfl⟩
            unfold LeanSVM.AccountView.setLamports LeanSVM.rawStoreU64
              LeanSVM.AccountView.dataLen LeanSVM.rawLoadU64
              LeanSVM.AccountView.dataPtr LeanSVM.AccountView.ownerPtr at h
            dsimp only at h
            -- state after the two lamport stores
            have hu72 : ((sadd.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                (sadd.readU64 (recipient + 72) + sadd.readU64 (target + 72))).readU64
                (target + 72) = 0 := by
              rw [rd _ (recipient + 72) (target + 72) _ (by omega) (by omega) (by omega)]
              exact SvmState.readU64_writeU64_same sadd (target + 72) 0
            have huR : ((sadd.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                (sadd.readU64 (recipient + 72) + sadd.readU64 (target + 72))).readU64
                (recipient + 72) =
                sadd.readU64 (recipient + 72) + sadd.readU64 (target + 72) :=
              SvmState.readU64_writeU64_same _ _ _
            by_cases hd : ((sadd.writeU64 (target + 72) 0).writeU64 (recipient + 72)
                (sadd.readU64 (recipient + 72) + sadd.readU64 (target + 72))).readU64
                (target + 80) ≥ 8
            · simp only [hd, ↓reduceIte] at h
              cases h
              apply finish
              · rw [rd _ (target + ABI.accDataOffset) (target + 72) 0 (by omega) (by omega) (by omega)]
                exact hu72
              · rw [rd _ (target + ABI.accDataOffset) (recipient + 72) 0 (by omega) (by omega) (by omega)]
                exact huR
            · simp only [hd, ↓reduceIte] at h
              cases h
              exact finish _ hu72 huR
        · unfold SolanaM.require at h; simp [SolanaM.fail] at h
