module
public import LogRank.PPTBi.Pair

/-! Average over old and new sites to halve the error. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Bi
open Entropy Matrix Finset
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker
open Mirror Real

variable {A B C D I J K X S R : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J] [Fintype K] [Fintype X] [Fintype S] [Fintype R]

open Site
variable [DecidableEq S]

variable {G : State (A × (S → Flags.Site B))}
    {P : State ((A × (S → Flags.Site B)) × (A × (S → Flags.Site B)))}

lemma symm_eq (h : Symmetric G) (i j : S) : output G i = output G j := by
  rw [output,output,h.one i j]

lemma output_marginal [DecidableEq R] (e : R ↪ S) (i : R) :
    output (marginal G e) i = output G (e i) := by
  rw [output,one_marginal]
  rfl

lemma symm_close [Nonempty S] {M : Mat (A × B)} (ν : S → ℝ)
    (h : ∀ i, Close M (output G i) (ν i)) (j : S) :
    Close M (output (symmetrize G) j) ((equiprobable S).E ν) := by
  rw [output,one_symmetrize]
  simp only [mean,map_sum,map_smul]
  exact Close.mix _ (output G) ν h

def toll (S : Type) (ε : ℝ) : S ⊕ S → ℝ := Sum.elim (fun _ => 0) (fun _ => ε)

omit [DecidableEq S] in
lemma half [Nonempty S] (ε : ℝ) :
    (equiprobable (S ⊕ S)).E (toll S ε) = ε/2 := by
  rw [equiprobable_E,Fintype.sum_sum_type]
  simp only [toll,Sum.elim_inl,Sum.elim_inr,sum_const_zero,zero_add,sum_const,card_univ,
    nsmul_eq_mul,Fintype.card_sum,Nat.cast_add]
  have h : (0:ℝ) < Fintype.card S := by positivity
  field_simp
  ring

variable [DecidableEq A] [DecidableEq B]

theorem doubled [Nonempty S] (hs : Symmetric G) (h : Reflects G P) {ε : ℝ}
    (he : ∀ i : S, √(2 * conditional G (atSite A (Flags.Site B) i)) ≤ ε)
    (i : S) (j : S ⊕ S) :
    Close (output G i) (output (symmetrize (double (Flags.flip B) P)) j) (ε/2) := by
  rw [← half (S := S)]
  apply symm_close
  intro y
  cases y with
  | inl u =>
    rw [left_copy h.1,symm_eq hs u i]
    exact Close.refl _
  | inr u =>
    rw [symm_eq hs i u]
    exact (right_copy h u).mono (he u)

end LogRank.PPT.Bi
