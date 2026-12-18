import LeanMultisig.Model.Proofs

open LeanMultisig.Model in
theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  -- Invariant maintained by every successful vote step.
  let Inv : Proposal → Prop := fun q =>
    q.approved.Nodup ∧ q.rejected.Nodup ∧
    (∀ k, k ∈ q.approved → k ∉ q.rejected) ∧
    (∀ k ∈ q.approved, ms.memberHasPermission k .vote = true) ∧
    (∀ t, q.status = .approved t → ms.threshold ≤ q.approved.length)
  have step : ∀ (q q' : Proposal) (v : Bool × Pubkey × Int),
      Inv q →
      (if v.1 then proposalApprove ms q v.2.1 v.2.2
       else proposalReject ms q v.2.1 v.2.2) = .ok q' →
      Inv q' := by
    intro q q' v hInv hstep
    obtain ⟨hndA, hndR, hdisj, hperm, _⟩ := hInv
    by_cases hv : v.1 = true
    · rw [if_pos hv] at hstep
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalApprove_preserves_disjoint_and_nodup
          ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
      have hvote := (LeanMultisig.Model.Proofs.proposalApprove_requires_vote
        ms q q' v.2.1 v.2.2 hstep).2
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · -- every approved key either is the new voter or was already approved
        intro k hk
        -- q'.approved = insertKeySorted v.2.1 q.approved
        have hmem : k = v.2.1 ∨ k ∈ q.approved := by
          unfold proposalApprove at hstep
          split at hstep; · cases hstep
          split at hstep; · cases hstep
          cases hst : q.status with
          | active _ =>
              rw [hst] at hstep
              dsimp only at hstep
              split at hstep; · cases hstep
              split at hstep; · cases hstep
              cases hstep
              exact (LeanMultisig.Model.Proofs.mem_insertKeySorted v.2.1 k q.approved).mp hk
          | _ => rw [hst] at hstep; cases hstep
        cases hmem with
        | inl h => subst h; exact hvote
        | inr h => exact hperm k h
      · intro t ht
        exact LeanMultisig.Model.Proofs.proposalApprove_approved_implies_threshold
          ms q q' v.2.1 v.2.2 t hstep ht
    · have hvf : v.1 = false := by cases hb : v.1 <;> simp_all
      rw [if_neg (by simp [hvf])] at hstep
      obtain ⟨h1, h2, h3⟩ :=
        LeanMultisig.Model.Proofs.proposalReject_preserves_disjoint_and_nodup
          ms q q' v.2.1 v.2.2 hndA hndR hdisj hstep
      refine ⟨h1, h2, h3, ?_, ?_⟩
      · intro k hk
        have hmem : k ∈ q.approved := by
          unfold proposalReject at hstep
          split at hstep; · cases hstep
          split at hstep; · cases hstep
          cases hst : q.status with
          | active _ =>
              rw [hst] at hstep
              dsimp only at hstep
              split at hstep; · cases hstep
              split at hstep; · cases hstep
              cases hstep
              exact LeanMultisig.Model.Proofs.mem_removeKey_imp v.2.1 k q.approved hk
          | _ => rw [hst] at hstep; cases hstep
        exact hperm k hmem
      · intro t ht
        -- reject never produces Approved: old status active, new rejected or old
        exfalso
        unfold proposalReject at hstep
        split at hstep; · cases hstep
        split at hstep; · cases hstep
        cases hst : q.status with
        | active _ =>
            rw [hst] at hstep
            dsimp only at hstep
            split at hstep; · cases hstep
            split at hstep; · cases hstep
            cases hstep
            dsimp only at ht
            split at ht <;> cases ht
        | _ => rw [hst] at hstep; cases hstep
  -- fold the invariant over the vote list
  have foldInv : ∀ (vs : List (Bool × Pubkey × Int)) (q q' : Proposal),
      Inv q →
      vs.foldlM (fun (r : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms r v.2.1 v.2.2
        else proposalReject ms r v.2.1 v.2.2) q = .ok q' →
      Inv q' := by
    intro vs
    induction vs with
    | nil =>
        intro q q' hInv h
        simp only [List.foldlM_nil] at h
        cases h
        exact hInv
    | cons v vs ih =>
        intro q q' hInv h
        simp only [List.foldlM_cons] at h
        cases hstep : (if v.1 then proposalApprove ms q v.2.1 v.2.2
                       else proposalReject ms q v.2.1 v.2.2) with
        | error e => rw [hstep] at h; cases h
        | ok q1 =>
            rw [hstep] at h
            dsimp only [bind, Except.bind] at h
            exact ih q1 q' (step q q1 v hInv hstep) h
  -- initial proposal: empty lists, active status
  have hInv0 : Inv p0 := by
    unfold proposalCreate at hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    split at hcreate; · cases hcreate
    cases hcreate
    refine ⟨by simp, by simp, by simp, by simp, ?_⟩
    intro t ht
    cases ht
  obtain ⟨hndA, _, _, hperm, hthr⟩ := foldInv votes p0 p hInv0 hrun
  exact ⟨hndA, hperm, hthr ts happ⟩
