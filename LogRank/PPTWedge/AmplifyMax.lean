module
public import LogRank.PPTWedge.AmplifyBound

/-! The optimal product value is attained and multiplies exactly. -/
@[expose] public section
noncomputable section
namespace LogRank.PPT.Wedge
open Matrix Finset Equiv
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker

variable {A B C D I J : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype J]

def atom [DecidableEq A] (a : A) : State A :=
  ket (fun i => if a = i then 1 else 0) (by simp [apply_ite Norm.norm, ite_pow])

def hSep (M : Mat (A × B)) : ℝ := sSup {z | ∃ α β, score M α β = z}

lemma max_value {M : Mat (A × B)} {m : ℝ} (h : ∀ α β, score M α β ≤ m)
    (α : State A) (β : State B) (he : score M α β = m) : hSep M = m := by
  have ht : IsGreatest {z | ∃ α β, score M α β = z} m := by
    refine ⟨⟨α, β, he⟩, ?_⟩
    rintro z ⟨x,y,rfl⟩
    exact h x y
  exact ht.csSup_eq

lemma attained [Nonempty A] [Nonempty B] (M : Mat (A × B)) :
    ∃ α β, score M α β = hSep M ∧ ∀ α' β', score M α' β' ≤ hSep M := by
  let f (p : Mat A × Mat B) := (M * (p.1 ⊗ₖ p.2)).trace.re
  have hf : Continuous f := by
    unfold f
    apply Complex.continuous_re.comp
    apply Continuous.matrix_trace
    apply Continuous.matrix_mul continuous_const
    apply continuous_matrix
    intro i j
    exact (continuous_fst.matrix_elem _ _).mul (continuous_snd.matrix_elem _ _)
  have hn : (densities A ×ˢ densities B).Nonempty :=
    ⟨((atom (Classical.arbitrary A)).A, (atom (Classical.arbitrary B)).A),
      (atom (Classical.arbitrary A)).mem, (atom (Classical.arbitrary B)).mem⟩
  obtain ⟨p, hp, hmax⟩ := ((densities_compact A).prod (densities_compact B)).exists_isMaxOn hn
    hf.continuousOn
  let α : State A := ⟨p.1, hp.1.1, hp.1.2⟩
  let β : State B := ⟨p.2, hp.2.1, hp.2.2⟩
  have he : ∀ ρ σ, score M ρ σ ≤ f p := fun ρ σ => hmax (a := (ρ.A,σ.A)) ⟨ρ.mem,σ.mem⟩
  rw [max_value he α β rfl]
  exact ⟨α, β, rfl, he⟩

omit [Fintype A] [Fintype B] in
lemma SepPositive.psd {M : Mat (A × B)} (h : SepPositive M) : M.PosSemidef := by
  obtain ⟨R, _, P, Q, hp, rfl⟩ := h
  exact posSemidef_sum _ fun i _ => (hp i).1.kronecker (hp i).2

lemma product_score {M : Mat (A × B)} {N : Mat (C × D)} (hm : M.PosSemidef) (hn : N.PosSemidef)
    (α : State A) (β : State B) (γ : State C) (δ : State D) :
    score (paired M N) (α.tensor γ) (β.tensor δ) = score M α β * score N γ δ := by
  rw [score, paired_state, paired_trace, ← score_real hm, ← score_real hn, ← Complex.ofReal_mul,
    Complex.ofReal_re]

lemma hSep_empty {A B : Type} [Fintype A] [Fintype B] (M : Mat (A × B)) (h : IsEmpty (A × B)) :
    hSep M = 0 := by
  rw [hSep, ← Real.sSup_empty]
  congr 1
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro _ ⟨α, β, _⟩
  exact h.false (Classical.choice α.nonempty, Classical.choice β.nonempty)

/-- Exact multiplication, also when a local space is empty. -/
theorem hSep_paired {M : Mat (A × B)} {N : Mat (C × D)}
    (hm : SepPositive M) (hn : N.PosSemidef) : hSep (paired M N) = hSep M * hSep N := by
  cases isEmpty_or_nonempty (A × B) with
  | inl h =>
    rw [hSep_empty M h, zero_mul]
    exact hSep_empty _ ⟨fun x => h.false (x.1.1,x.2.1)⟩
  | inr h =>
    obtain ⟨⟨a,b⟩⟩ := h
    have : Nonempty A := ⟨a⟩
    have : Nonempty B := ⟨b⟩
    cases isEmpty_or_nonempty (C × D) with
    | inl h =>
      rw [hSep_empty N h, mul_zero]
      exact hSep_empty _ ⟨fun x => h.false (x.1.2,x.2.2)⟩
    | inr h =>
      obtain ⟨⟨c,d⟩⟩ := h
      have : Nonempty C := ⟨c⟩
      have : Nonempty D := ⟨d⟩
      obtain ⟨α,β,hα,hM⟩ := attained M
      obtain ⟨γ,δ,hγ,hN⟩ := attained N
      refine max_value (paired_bound hm hM hN ((score_nonneg hn γ δ).trans_eq hγ))
        (α.tensor γ) (β.tensor δ) ?_
      rw [product_score hm.psd hn, hα, hγ]

end LogRank.PPT.Wedge
