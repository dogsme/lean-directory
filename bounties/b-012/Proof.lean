import FoundraSpendQuota

open LeanSVM LeanSVM.Verify

namespace Foundra.SpendQuota

/-- Peel a state-preserving step off a bind chain whose outcome is success or error 0. -/
private theorem peel_out {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β}
    {c : UInt64} {s s' : SvmState}
    (hm : ∀ (a : α) (t : SvmState), m s = .ok a t → t = s)
    (h : (m >>= f) s = .ok b s' ∨ (m >>= f) s = .err c s') :
    (∃ t, m s = .err c t) ∨
      ∃ a, m s = .ok a s ∧ (f a s = .ok b s' ∨ f a s = .err c s') := by
  cases hm_eq : m s with
  | err c' t =>
    left
    refine ⟨t, ?_⟩
    rcases h with h | h
    · simp [Bind.bind, SolanaM.bind, hm_eq] at h
    · have hc : c' = c := by
        simp only [Bind.bind, SolanaM.bind, hm_eq, SvmStep.err.injEq] at h
        exact h.1
      rw [hc]
  | ok a t =>
    right
    have ht : t = s := hm a t hm_eq
    subst ht
    refine ⟨a, rfl, ?_⟩
    rcases h with h | h <;> simp only [Bind.bind, SolanaM.bind, hm_eq] at h
    · exact Or.inl h
    · exact Or.inr h

private theorem peel_ok {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {b : β} {s s' : SvmState}
    (hm : ∀ (a : α) (t : SvmState), m s = .ok a t → t = s)
    (h : (m >>= f) s = .ok b s') : ∃ a, m s = .ok a s ∧ f a s = .ok b s' := by
  rcases (bind_ok_iff m f b s s').mp h with ⟨a, t, h1, h2⟩
  have ht : t = s := hm a t h1
  subst ht
  exact ⟨a, h1, h2⟩

private theorem peel_err {α β : Type} {m : SolanaM α} {f : α → SolanaM β} {c : UInt64}
    {s s' : SvmState}
    (hm : ∀ (a : α) (t : SvmState), m s = .ok a t → t = s)
    (h : (m >>= f) s = .err c s') :
    (∃ t, m s = .err c t) ∨ ∃ a, m s = .ok a s ∧ f a s = .err c s' := by
  cases hm_eq : m s with
  | err c' t =>
    left
    refine ⟨t, ?_⟩
    have hc : c' = c := by
      simp only [Bind.bind, SolanaM.bind, hm_eq, SvmStep.err.injEq] at h
      exact h.1
    rw [hc]
  | ok a t =>
    right
    have ht : t = s := hm a t hm_eq
    subst ht
    refine ⟨a, rfl, ?_⟩
    simpa only [Bind.bind, SolanaM.bind, hm_eq] using h

private theorem require_ne_err_zero {c : Bool} {e : UInt64} (he : e ≠ 0) (s t : SvmState) :
    SolanaM.require c e s ≠ .err 0 t := by
  intro h
  unfold SolanaM.require at h
  split at h
  · cases h
  · cases h; exact he rfl

private theorem require_preserves (c : Bool) (e : UInt64) (s : SvmState) :
    ∀ (a : Unit) (t : SvmState), SolanaM.require c e s = .ok a t → t = s :=
  fun a t h => ((require_ok_iff c e a s t).mp h).2

private theorem rawLoadU8_preserves (p : Ptr) (s : SvmState) :
    ∀ (a : UInt8) (t : SvmState), rawLoadU8 p s = .ok a t → t = s :=
  fun a t h => by cases h; rfl

private theorem rawLoadU64_preserves (p : Ptr) (s : SvmState) :
    ∀ (a : UInt64) (t : SvmState), rawLoadU64 p s = .ok a t → t = s :=
  fun a t h => by cases h; rfl

private theorem requireNonDup_preserves (acc : AccountView) (s : SvmState) :
    ∀ (a : Unit) (t : SvmState), (AccountView.requireNonDup acc) s = .ok a t → t = s := by
  intro a t h
  unfold AccountView.requireNonDup at h
  rcases peel_ok (rawLoadU8_preserves acc s) h with ⟨v, -, h⟩
  exact ((require_ok_iff _ _ a s t).mp h).2

private theorem requireNonDup_ne_err_zero (acc : AccountView) (s t : SvmState) :
    (AccountView.requireNonDup acc) s ≠ .err 0 t := by
  intro h
  unfold AccountView.requireNonDup at h
  rcases peel_err (rawLoadU8_preserves acc s) h with
    ⟨t', hc⟩ | ⟨v, -, h⟩
  · cases hc
  · exact require_ne_err_zero (by decide) s t h

private theorem requireWritable_preserves (acc : AccountView) (s : SvmState) :
    ∀ (a : Unit) (t : SvmState), (AccountView.requireWritable acc) s = .ok a t → t = s := by
  intro a t h
  simp only [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind,
    Pure.pure, SolanaM.pure] at h
  exact ((require_ok_iff _ _ a s t).mp h).2

private theorem requireWritable_ne_err_zero (acc : AccountView) (s t : SvmState) :
    (AccountView.requireWritable acc) s ≠ .err 0 t := by
  intro h
  simp only [AccountView.requireWritable, AccountView.isWritable, rawLoadU8, Bind.bind, SolanaM.bind,
    Pure.pure, SolanaM.pure] at h
  exact require_ne_err_zero (by decide) s t h

private theorem requireSigner_preserves (acc : AccountView) (s : SvmState) :
    ∀ (a : Unit) (t : SvmState), (AccountView.requireSigner acc) s = .ok a t → t = s := by
  intro a t h
  simp only [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind,
    Pure.pure, SolanaM.pure] at h
  exact ((require_ok_iff _ _ a s t).mp h).2

private theorem requireSigner_ne_err_zero (acc : AccountView) (s t : SvmState) :
    (AccountView.requireSigner acc) s ≠ .err 0 t := by
  intro h
  simp only [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind,
    Pure.pure, SolanaM.pure] at h
  exact require_ne_err_zero (by decide) s t h

private theorem pubkeyEq_preserves (p1 p2 : Ptr) (s : SvmState) :
    ∀ (a : Bool) (t : SvmState), pubkeyEq p1 p2 s = .ok a t → t = s :=
  fun a t h => ((pubkeyEq_ok_iff p1 p2 a s t).mp h).2

private theorem requireKeyEq_preserves (p1 p2 : Ptr) (e : UInt64) (s : SvmState) :
    ∀ (a : Unit) (t : SvmState), requireKeyEq p1 p2 e s = .ok a t → t = s := by
  intro a t h
  unfold requireKeyEq at h
  rcases peel_ok (pubkeyEq_preserves p1 p2 s) h with ⟨v, -, h⟩
  exact ((require_ok_iff _ _ a s t).mp h).2

private theorem requireKeyEq_ne_err_zero {p1 p2 : Ptr} {e : UInt64} (he : e ≠ 0)
    (s t : SvmState) :
    requireKeyEq p1 p2 e s ≠ .err 0 t := by
  intro h
  unfold requireKeyEq at h
  rcases peel_err (pubkeyEq_preserves p1 p2 s) h with
    ⟨t', hc⟩ | ⟨v, -, h⟩
  · have hok : pubkeyEq p1 p2 s =
        .ok (decide (readPubkey s p1 = readPubkey s p2)) s :=
      (pubkeyEq_ok_iff p1 p2 _ s s).mpr ⟨rfl, rfl⟩
    rw [hok] at hc; cases hc
  · exact require_ne_err_zero he s t h

private theorem signer_of_requireSigner (acc : AccountView) (state result : SvmState)
    (h : (AccountView.requireSigner acc) state = .ok () result) :
    state.readU8 (acc + ABI.accIsSignerOffset) ≠ 0 := by
  simp only [AccountView.requireSigner, AccountView.isSigner, rawLoadU8, Bind.bind, SolanaM.bind,
    Pure.pure, SolanaM.pure] at h
  have hc := ((require_ok_iff _ _ () state result).mp h).1
  intro hs
  simp [hs] at hc

private theorem nextCursor_spec (acc : AccountView) (state : SvmState) :
    ∃ after : Ptr, AccountView.nextCursor acc state = .ok after state := by
  cases h : AccountView.nextCursor acc state with
  | err code s' =>
    exfalso
    unfold AccountView.nextCursor at h
    rcases peel_err (rawLoadU8_preserves acc state) h with
      ⟨t', hc⟩ | ⟨dup, -, h⟩
    · cases hc
    · by_cases hd : (dup == ABI.nonDupMarker) = true
      · rw [if_pos hd] at h
        rcases peel_err (rawLoadU64_preserves _ state) h with
          ⟨t', hc⟩ | ⟨dlen, -, h⟩
        · cases hc
        · dsimp only [Pure.pure, SolanaM.pure] at h
          cases h
      · rw [if_neg hd] at h
        dsimp only [Pure.pure, SolanaM.pure] at h
        cases h
  | ok after s' =>
    refine ⟨after, ?_⟩
    have hs' : s' = state := by
      unfold AccountView.nextCursor at h
      rcases peel_ok (rawLoadU8_preserves acc state) h with ⟨dup, -, h⟩
      by_cases hd : (dup == ABI.nonDupMarker) = true
      · rw [if_pos hd] at h
        rcases peel_ok (rawLoadU64_preserves _ state) h with ⟨dlen, -, h⟩
        dsimp only [Pure.pure, SolanaM.pure] at h
        exact (SvmStep.ok.inj h).2.symm
      · rw [if_neg hd] at h
        dsimp only [Pure.pure, SolanaM.pure] at h
        exact (SvmStep.ok.inj h).2.symm
    rw [hs']

private theorem parse2_two (input authority : Ptr) (state : SvmState)
    (count : state.readU64 input = 2)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state) :
    ∃ after : Ptr, Input.parse2 input state =
      .ok (Input.firstAccount input, authority,
        { ptr := after + 8, len := state.readU64 after }, after + 8 + state.readU64 after) state := by
  obtain ⟨after, hafter⟩ := nextCursor_spec authority state
  refine ⟨after, ?_⟩
  unfold Input.parse2
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨2, state, ?_, ?_⟩
  · simp [Input.numAccounts, rawLoadU64, count]
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨(), state, ?_, ?_⟩
  · simp [SolanaM.require, SolanaM.pure]
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨authority, state, second, ?_⟩
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨after, state, hafter, ?_⟩
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨after, state, ?_, ?_⟩
  · unfold Input.skipAccounts
    simp
  refine (bind_ok_iff _ _ _ _ _).mpr ⟨state.readU64 after, state, rfl, ?_⟩
  rfl

private theorem key_of_reserveQuota (quota authority : AccountView) (sequence amount : UInt64)
    (state result : SvmState)
    (initialized : state.readU64 (AccountView.dataPtr quota) = 1)
    (h : reserveQuota quota authority sequence amount state = .ok () result ∨
      reserveQuota quota authority sequence amount state = .err 0 result) :
    readPubkey state (AccountView.dataPtr quota + authorityOffset) =
      readPubkey state (AccountView.keyPtr authority) := by
  unfold reserveQuota AccountView.readDataU64 at h
  rcases peel_out (rawLoadU64_preserves _ state) h with
    ⟨t', hc⟩ | ⟨version, hversion, h⟩
  · cases hc
  · cases hversion
    rcases peel_out (require_preserves _ _ state) h with
      ⟨t', hc⟩ | ⟨u, hrequire, h⟩
    · have hversion1 : state.readU64 (quota + (ABI.accDataOffset + 0)) = 1 := by
        simpa [AccountView.dataPtr] using initialized
      rw [hversion1] at hc
      exact absurd hc (require_ne_err_zero (by decide) state t')
    · rcases peel_out (requireKeyEq_preserves _ _ _ state) h with
        ⟨t', hc⟩ | ⟨u, hkey, -⟩
      · exact absurd hc (requireKeyEq_ne_err_zero (by decide) state t')
      · unfold requireKeyEq at hkey
        rcases peel_ok (pubkeyEq_preserves _ _ state) hkey with ⟨eq, hpub, hreq⟩
        have hpub' := (pubkeyEq_ok_iff _ _ eq state state).mp hpub
        rcases hpub' with ⟨rfl, -⟩
        have hdec : decide (readPubkey state (AccountView.dataPtr quota + authorityOffset) =
            readPubkey state (AccountView.keyPtr authority)) = true :=
          ((require_ok_iff _ _ u state state).mp hreq).1
        exact of_decide_eq_true hdec

end Foundra.SpendQuota

open LeanSVM LeanSVM.Verify in
theorem Foundra.SpendQuota.entrypoint_reserve_signed_by_stored_authority (input authority : Ptr)
    (state result : SvmState)
    (second : AccountView.nextCursor (Input.firstAccount input) state = .ok authority state)
    (initialized : state.readU64 (AccountView.dataPtr (Input.firstAccount input)) = 1)
    (accepted : SolanaM.runEntry (entrypoint input) state = (0, result)) :
    state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 ∧
      readPubkey state (AccountView.dataPtr (Input.firstAccount input) + authorityOffset) =
        readPubkey state (AccountView.keyPtr authority) := by
  have hok : entrypoint input state = .ok () result ∨
      entrypoint input state = .err 0 result := by
    unfold SolanaM.runEntry at accepted
    cases h : entrypoint input state with
    | err code s' =>
      rw [h] at accepted
      cases accepted
      exact Or.inr rfl
    | ok u s' =>
      rw [h] at accepted
      cases accepted
      cases u
      exact Or.inl rfl
  unfold entrypoint at hok
  rcases Foundra.SpendQuota.peel_out (m := Input.numAccounts input)
    (fun a t h => by unfold Input.numAccounts rawLoadU64 at h; cases h; rfl) hok with
    ⟨t', hc⟩ | ⟨count, hcount, hok⟩
  · unfold Input.numAccounts rawLoadU64 at hc; cases hc
  unfold Input.numAccounts rawLoadU64 at hcount
  cases hcount
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.require_preserves _ _ state) hok with
    ⟨t', hc⟩ | ⟨u, hrequire, hok⟩
  · exact absurd hc (Foundra.SpendQuota.require_ne_err_zero (by decide) state t')
  have hcount2 : state.readU64 input = 2 := by
    have hc := ((require_ok_iff _ _ u state state).mp hrequire).1
    exact of_decide_eq_true (by simpa using hc)
  obtain ⟨after, hparse⟩ := Foundra.SpendQuota.parse2_two input authority state hcount2 second
  rcases Foundra.SpendQuota.peel_out (m := Input.parse2 input)
    (fun a t h => by rw [hparse] at h; cases h; rfl) hok with
    ⟨t', hc⟩ | ⟨parsed, hparsed, hok⟩
  · rw [hparse] at hc; cases hc
  rw [hparse] at hparsed
  cases hparsed
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.require_preserves _ _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.require_ne_err_zero (by decide) state t')
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.requireNonDup_preserves _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.requireNonDup_ne_err_zero _ state t')
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.requireNonDup_preserves _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.requireNonDup_ne_err_zero _ state t')
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.requireWritable_preserves _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.requireWritable_ne_err_zero _ state t')
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.requireSigner_preserves _ state) hok with
    ⟨t', hc⟩ | ⟨u, hsigner, hok⟩
  · exact absurd hc (Foundra.SpendQuota.requireSigner_ne_err_zero _ state t')
  have signer : state.readU8 (authority + ABI.accIsSignerOffset) ≠ 0 :=
    Foundra.SpendQuota.signer_of_requireSigner authority state state hsigner
  rcases Foundra.SpendQuota.peel_out
      (Foundra.SpendQuota.requireKeyEq_preserves _ _ _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.requireKeyEq_ne_err_zero (by decide) state t')
  rcases Foundra.SpendQuota.peel_out (m := AccountView.dataLen _)
    (fun a t h => by unfold AccountView.dataLen rawLoadU64 at h; cases h; rfl) hok with
    ⟨t', hc⟩ | ⟨size, -, hok⟩
  · unfold AccountView.dataLen rawLoadU64 at hc; cases hc
  rcases Foundra.SpendQuota.peel_out (Foundra.SpendQuota.require_preserves _ _ state) hok with
    ⟨t', hc⟩ | ⟨u, -, hok⟩
  · exact absurd hc (Foundra.SpendQuota.require_ne_err_zero (by decide) state t')
  rcases Foundra.SpendQuota.peel_out (m := loadU64 _ _)
    (fun a t h => ((loadU64_ok_iff _ _ a state t).mp h).2) hok with
    ⟨t', hc⟩ | ⟨operation, -, hok⟩
  · unfold loadU64 rawLoadU64 at hc; cases hc
  rcases Foundra.SpendQuota.peel_out (m := loadU64 _ _)
    (fun a t h => ((loadU64_ok_iff _ _ a state t).mp h).2) hok with
    ⟨t', hc⟩ | ⟨first, -, hok⟩
  · unfold loadU64 rawLoadU64 at hc; cases hc
  rcases Foundra.SpendQuota.peel_out (m := loadU64 _ _)
    (fun a t h => ((loadU64_ok_iff _ _ a state t).mp h).2) hok with
    ⟨t', hc⟩ | ⟨secondAmt, -, hok⟩
  · unfold loadU64 rawLoadU64 at hc; cases hc
  refine ⟨signer, ?_⟩
  by_cases hop1 : (operation == 1) = true
  · rw [if_pos hop1] at hok
    have hrej := Foundra.SpendQuota.initializeQuotaRejectsInitialized
      (Input.firstAccount input) authority first secondAmt state
      (by rw [initialized]; decide)
    rcases hok with hok | hok
    · have hrun : SolanaM.runEntry
          (initializeQuota (Input.firstAccount input) authority first secondAmt) state =
          (0, result) := by
        unfold SolanaM.runEntry
        rw [hok]
      rw [hrun] at hrej
      exact absurd hrej.1 (by decide)
    · have hrun : SolanaM.runEntry
          (initializeQuota (Input.firstAccount input) authority first secondAmt) state =
          (0, result) := by
        unfold SolanaM.runEntry
        rw [hok]
      rw [hrun] at hrej
      exact absurd hrej.1 (by decide)
  · rw [if_neg hop1] at hok
    by_cases hop2 : (operation == 2) = true
    · rw [if_pos hop2] at hok
      exact Foundra.SpendQuota.key_of_reserveQuota _ _ _ _ _ _ initialized hok
    · rw [if_neg hop2] at hok
      rcases hok with hok | hok <;> cases hok
