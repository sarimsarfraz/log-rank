module
public import LogRank.PPTBi.Step
public import LogRank.PPTBi.Length
public import LogRank.PPTInfinite.Main

/-! A separable approximation preserving both single-site marginals. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

open Site

variable {k : ℕ} {G : State (A × (Fin k → Flags.Site B))}

/-- All finite iteration lengths have the same bound, including at dimension one. -/
theorem extend (i : Fin k) (hs : Symmetric G) (n : ℕ) :
    ∃ (l : ℕ) (j : Fin l) (H : State (A × (Fin l → Flags.Site B))),
      k + n ≤ l ∧ Symmetric H ∧
      Close (output G i) (output H j) (11 * √(log (Fintype.card A:ℝ)/k)) := by
  induction n generalizing k with
  | zero => exact ⟨k,i,G,le_rfl,hs,(Close.refl _).mono (by positivity)⟩
  | succ n ih =>
    obtain ⟨m,u,Q,hm,hq,he⟩ := step i hs
    obtain ⟨l,j,H,hl,ht,hc⟩ := ih u hq
    have hk : 0 < k := Nat.zero_le _ |>.trans_lt i.isLt
    have hd : 0 ≤ log (Fintype.card A:ℝ) :=
      log_nonneg (by exact_mod_cast Fintype.card_pos_iff.mpr G.leftMarg.nonempty)
    exact ⟨l,j,H,by omega,ht,(he.trans hc).mono (length_cost hk hm hd)⟩

theorem approximation : Approximation 11 := by
  intro A B _ _ k i G hs
  let ε := 11 * √(log (Fintype.card A:ℝ)/k)
  suffices hex : ∀ n : ℕ, ∃ (l : ℕ) (j : Fin l) (H : State (A × (Fin l → Flags.Site B))),
      n ≤ l ∧ Symmetric H ∧ Close (Site.one G i).A (output H j) ε by
    obtain ⟨M,hM,hm⟩ := Site.limit (closed_flags (Site.one G i).A ε) hex
    exact ⟨⟨Flags.removeJoint M,(Flags.remove_density hM).1,(Flags.remove_density hM).2⟩,
      Flags.remove_separable hM,hm⟩
  intro n
  obtain ⟨l,j,H,hl,ht,hc⟩ := extend i (Flags.initialize_symm hs) n
  have h : output (Flags.initialize G) i = (Site.one G i).A := by
    rw [output,Flags.initialize_one,Flags.initial_inverse]
  rw [h] at hc
  exact ⟨l,j,H,by omega,ht,hc⟩

end LogRank.PPT.Bi
