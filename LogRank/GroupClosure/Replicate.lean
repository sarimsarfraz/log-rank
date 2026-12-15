module

public import LogRank.GroupClosure.Model
import all LogRank.Capacity

/-! Replicating descriptions on independent rows with additive keys. -/

@[expose] public section
noncomputable section
open scoped Classical
open Finset

namespace LogRank.GroupClosure

open Replicas

section
variable {R I A U M : Type} [DecidableEq R] (r : R)
    [Fintype R] [Fintype I] [Fintype U] [AddCommMonoid M]

private lemma sum_row_key (key : A → M) (z : R × I → A) :
    ∑ j, key (z j) = (∑ i, key (row r z i)) + ∑ s, ∑ i, key (rest r z s i) := by
  rw [Fintype.sum_prod_type,Fintype.sum_eq_add_sum_subtype_ne _ r]
  rfl

private lemma sum_stretch_key (key : A → M) (v : {s // s ≠ r} → I → A) (y : I ⊕ U → A) :
    (∑ j, key (stretch r v y j)) = (∑ i, key (y i)) + ∑ s, ∑ i, key (v s i) := by
  rw [Fintype.sum_sum_type,Fintype.sum_sum_type (fun i => key (y i))]
  simp only [stretch,Sum.elim_inl,Sum.elim_inr]
  rw [sum_row_key r key,row_pack,rest_pack,add_right_comm]
  rfl

variable [Fintype A] [DecidableEq I]

private lemma extend_cert (key : A → M) (p : A → ℝ) (hp : IsLaw p)
    (E : (I → A) → Prop) (g : (I → A) → A) {m : ℕ} {C : ℝ}
    (hcert : KeyCert key p E g m C) (F : (R × I → A) → Prop)
    (hF : ∀ t, F t → E (row r t)) :
    KeyCert key p F (fun t => g (row r t)) m C := by
  obtain ⟨i₀,ok,Y,hout,hok,hY⟩ := hcert
  refine ⟨tag r i₀,fun t u => F t ∧ ok (row r t) u,
    fun t u => stretch r (rest r t) (Y (row r t) u),?_,?_,?_⟩
  · intro t u ht
    obtain ⟨_,hg,hs⟩ := hout _ _ ht.2
    dsimp only
    refine ⟨ht.1,?_,?_⟩
    · rw [stretch_tag,hg]
    rw [sum_stretch_key r key,hs,sum_row_key r key t,add_right_comm]
  · intro t ht
    simpa only [ht,true_and] using hok _ (hF t ht)
  · intro y
    refine le_trans (le_of_eq ?_) (extend_output r p hp F ok Y hY y)
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      ite_congr rfl (fun _ => rfl) (fun _ => rfl)

end

theorem replication_theorem :
  ∀ (A I M : Type) [Fintype A] [Nonempty A] [AddCommMonoid M] [Fintype I] [DecidableEq I]
    (key : A → M) (p : A → ℝ) (N : ℕ) (E : (I → A) → Prop) (g : (I → A) → A) (m : ℕ) (C : ℝ),
    IsLaw p → 1 ≤ C → KeyCert key p E g m C →
    let F := fun x : Fin N × I → A => ∀ r : Fin N, E (fun i => x (r,i))
    mass p F = (mass p E) ^ N ∧
    ∀ r : Fin N,
    KeyCert key p F (fun x => g (fun i => x (r,i))) m C ∧
    ∀ (j : I) (h : (Fin N × I → A) → A),
    Uses (univ.erase (r,j)) h →
    ∃ h' : (I → A) → A, Uses (univ.erase j) h' ∧
      mass p (fun x => F x ∧ g (fun i => x (r,i)) = h x) ≤
      mass p (fun x => E x ∧ g x = h' x) := by
  intro A I M _ _ _ _ _ key p N E g m C hp _ hcert
  let F := fun z : Fin N × I → A => ∀ r, E (Replicas.row r z)
  refine ⟨?_,?_⟩
  · exact (Replicas.mass_all (R := Fin N) p E).trans (by rw [Fintype.card_fin])
  intro r
  have hF : ∀ z, F z → E (Replicas.row r z) := fun _ h => h r
  exact ⟨extend_cert r key p hp E g hcert F hF,Replicas.fix_rows r p hp E g F hF⟩

end LogRank.GroupClosure
