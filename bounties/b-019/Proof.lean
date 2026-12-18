import LeanBunker.Action

open LeanSVM

private theorem bind_eq {α β : Type} (m : SolanaM α) (f : α → SolanaM β) (s : SvmState) :
    (m >>= f) s = (match m s with | .ok a s' => f a s' | .err c s' => .err c s') := rfl

private theorem spure_eq {α : Type} (a : α) (s : SvmState) :
    (SolanaM.pure a) s = .ok a s := rfl

private theorem pure_eq {α : Type} (a : α) (s : SvmState) :
    (pure a : SolanaM α) s = .ok a s := rfl

private theorem map_eq {α β : Type} (f : α → β) (m : SolanaM α) (s : SvmState) :
    (f <$> m) s = (match m s with | .ok a s' => .ok (f a) s' | .err c s' => .err c s') := rfl

private theorem takeOpt_ok {p len off size : UInt64} {s s' : SvmState}
    {r : Bool × UInt64 × UInt64}
    (h : LeanBunker.Action.takeOpt p len off size s = .ok r s') :
    s' = s ∧ ((r = (false, 0, off + 1) ∧ s.readU8 (p + off) = 0) ∨
      (r = (true, off + 1, off + 1 + size) ∧ s.readU8 (p + off) = 1)) := by
  by_cases hoff : off < len
  · by_cases hf0 : s.readU8 (p + off) = 0
    · unfold LeanBunker.Action.takeOpt at h
      simp [bind_eq, spure_eq, pure_eq, SolanaM.require, loadU8, rawLoadU8, hoff, hf0] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨rfl, Or.inl ⟨rfl, hf0⟩⟩
    · by_cases hf1 : s.readU8 (p + off) = 1
      · by_cases hfit : off + 1 + size ≤ len
        · unfold LeanBunker.Action.takeOpt at h
          simp [bind_eq, spure_eq, map_eq, SolanaM.require, loadU8, rawLoadU8,
            hoff, hf1, hfit] at h
          obtain ⟨rfl, rfl⟩ := h
          exact ⟨rfl, Or.inr ⟨rfl, hf1⟩⟩
        · unfold LeanBunker.Action.takeOpt at h
          simp [bind_eq, spure_eq, map_eq, SolanaM.require, SolanaM.fail, loadU8,
            rawLoadU8, hoff, hf0, hf1, hfit] at h
      · unfold LeanBunker.Action.takeOpt at h
        simp [bind_eq, spure_eq, map_eq, SolanaM.require, SolanaM.fail, loadU8,
          rawLoadU8, hoff, hf0, hf1] at h
  · unfold LeanBunker.Action.takeOpt at h
    simp [bind_eq, spure_eq, SolanaM.require, SolanaM.fail, loadU8, rawLoadU8, hoff] at h

open LeanSVM in
theorem LeanBunker.Action.decode_ok_exact_layout (p len : UInt64) (s s' : SvmState)
    (a : LeanBunker.ActionView) (h : LeanBunker.Action.decode p len s = .ok a s') :
    (a.tag = 0 ∧ len = 73) ∨ (a.tag = 1 ∧ len = 65) ∨
    (a.tag = 2 ∧
      s.readU8 (p + 33) = (if a.hasUnixTs then 1 else 0) ∧
      s.readU8 (p + 34 + (if a.hasUnixTs then 8 else 0)) = (if a.hasEpoch then 1 else 0) ∧
      s.readU8 (p + 35 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0)) =
        (if a.hasCustodian then 1 else 0) ∧
      len = 36 + (if a.hasUnixTs then 8 else 0) + (if a.hasEpoch then 8 else 0) +
        (if a.hasCustodian then 32 else 0)) ∨
    (a.tag = 3 ∧ len = 899) ∨ (a.tag = 4 ∧ len = 2) := by
  have et0 : LeanBunker.Action.TAG_WITHDRAW = 0 := rfl
  have et1 : LeanBunker.Action.TAG_AUTHORIZE_WITHDRAWER = 1 := rfl
  have et2 : LeanBunker.Action.TAG_SET_LOCKUP = 2 := rfl
  have et3 : LeanBunker.Action.TAG_REPLACE_KEY = 3 := rfl
  have et4 : LeanBunker.Action.TAG_SET_THRESHOLD = 4 := rfl
  have el0 : LeanBunker.Action.WITHDRAW_LEN = 73 := rfl
  have el1 : LeanBunker.Action.AUTHORIZE_WITHDRAWER_LEN = 65 := rfl
  have el3 : LeanBunker.Action.REPLACE_KEY_LEN = 899 := rfl
  have el4 : LeanBunker.Action.SET_THRESHOLD_LEN = 2 := rfl
  by_cases hlen : 1 ≤ len
  · by_cases ht0 : s.readU8 p = 0
    · by_cases hl : len = 73
      · unfold LeanBunker.Action.decode at h
        simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
          loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, hl, et0, el0] at h
        obtain ⟨rfl, rfl⟩ := h
        exact Or.inl ⟨rfl, hl⟩
      · unfold LeanBunker.Action.decode at h
        simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
          loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, hl, et0, el0] at h
    · by_cases ht1 : s.readU8 p = 1
      · by_cases hl : len = 65
        · unfold LeanBunker.Action.decode at h
          simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
            loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, hl, et0, et1, el1] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr (Or.inl ⟨rfl, hl⟩)
        · unfold LeanBunker.Action.decode at h
          simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
            loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, hl, et0, et1, el1] at h
      · by_cases ht2 : s.readU8 p = 2
        · unfold LeanBunker.Action.decode at h
          simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
            loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, et0, et1, et2] at h
          cases h1 : LeanBunker.Action.takeOpt p len 33 8 s with
          | err c s1 => simp [h1] at h
          | ok r1 s1 =>
            obtain ⟨rfl, hr1⟩ := takeOpt_ok h1
            cases h2 : LeanBunker.Action.takeOpt p len r1.2.snd 8 s1 with
            | err c s2 => simp [h1, h2] at h
            | ok r2 s2 =>
              obtain ⟨rfl, hr2⟩ := takeOpt_ok h2
              cases h3 : LeanBunker.Action.takeOpt p len r2.2.snd 32 s2 with
              | err c s3 => simp [h1, h2, h3] at h
              | ok r3 s3 =>
                obtain ⟨rfl, hr3⟩ := takeOpt_ok h3
                by_cases hfin : r3.2.snd = len
                · rcases hr1 with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
                    rcases hr2 with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
                    rcases hr3 with ⟨rfl, hf3⟩ | ⟨rfl, hf3⟩ <;>
                    simp only [UInt64.reduceAdd] at h2 h3 hfin <;>
                    simp [h1, h2, h3, hfin, bind_eq, spure_eq, pure_eq, map_eq,
                      SolanaM.require, SolanaM.fail, loadU8, loadU64, rawLoadU8,
                      rawLoadU64] at h <;>
                    obtain ⟨rfl, rfl⟩ := h <;>
                    refine Or.inr (Or.inr (Or.inl ⟨rfl, ?_, ?_, ?_, ?_⟩)) <;>
                    simp only [UInt64.add_assoc, UInt64.reduceAdd] <;> simp_all
                · rcases hr1 with ⟨rfl, hf1⟩ | ⟨rfl, hf1⟩ <;>
                    rcases hr2 with ⟨rfl, hf2⟩ | ⟨rfl, hf2⟩ <;>
                    rcases hr3 with ⟨rfl, hf3⟩ | ⟨rfl, hf3⟩ <;>
                    simp only [UInt64.reduceAdd] at h2 h3 hfin <;>
                    simp [h1, h2, h3, hfin, bind_eq, spure_eq, pure_eq, map_eq,
                      SolanaM.require, SolanaM.fail, loadU8, loadU64, rawLoadU8,
                      rawLoadU64] at h
        · by_cases ht3 : s.readU8 p = 3
          · by_cases hl : len = 899
            · unfold LeanBunker.Action.decode at h
              simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
                loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, ht3, hl,
                et0, et1, et2, et3, el3] at h
              obtain ⟨rfl, rfl⟩ := h
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hl⟩)))
            · unfold LeanBunker.Action.decode at h
              simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
                loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, ht3, hl,
                et0, et1, et2, et3, el3] at h
          · by_cases ht4 : s.readU8 p = 4
            · by_cases hl : len = 2
              · unfold LeanBunker.Action.decode at h
                simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
                  loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, ht3, ht4,
                  hl, et0, et1, et2, et3, et4, el4] at h
                obtain ⟨rfl, rfl⟩ := h
                exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, hl⟩)))
              · unfold LeanBunker.Action.decode at h
                simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
                  loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, ht3, ht4,
                  hl, et0, et1, et2, et3, et4, el4] at h
            · unfold LeanBunker.Action.decode at h
              simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
                loadU8, loadU64, rawLoadU8, rawLoadU64, hlen, ht0, ht1, ht2, ht3, ht4,
                et0, et1, et2, et3, et4] at h
  · unfold LeanBunker.Action.decode at h
    simp [bind_eq, spure_eq, pure_eq, map_eq, SolanaM.require, SolanaM.fail,
      loadU8, loadU64, rawLoadU8, rawLoadU64, hlen] at h
