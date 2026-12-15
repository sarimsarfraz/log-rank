module
public import LogRank.TangentArity.Transport

/-! Finite-dimensional event transport. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Transport
open Real Finset Entropy Entropy.Law
open ScaleTransfer ScaleTransfer.Coord
open scoped Classical Matrix ComplexConjugate

variable {Ω I J : Type} [Fintype Ω] [Fintype I] [Fintype J] [DecidableEq J]
  {n : ℕ} {R ε τ : ℝ} (s : Site Ω)

lemma fin_event (A : Fin n → I → ℂ) (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : n * fee ε τ ≤ 1) (S : (Fin n → Ω) → Prop)
    (hs : 0 < (s.u.samples (Fin n)).prob S)
    (h : ∀ z, S z → R ≤ F (move A (s.v ∘ z))) :
    R - (s.u.samples (Fin n)).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(-log ((s.u.samples (Fin n)).prob S)) + 1 := by
  have hh := fin_bound s ((s.u.samples (Fin n)).condition S) A F hf he hA hd hn
  rw [condition_KL _ _ hs] at hh
  refine le_trans (sub_le_sub ?_ le_rfl) hh
  · rw [← ((s.u.samples (Fin n)).condition S).E_const R]
    refine E_mono _ fun x hx => h x ?_
    exact ((s.u.samples (Fin n)).condition_pos_iff S hs x).mp hx |>.2

lemma sample_change (p : Law Ω) (e : Fin n ≃ J) (f : (J → Ω) → ℝ) :
    (p.samples J).E f = (p.samples (Fin n)).E (fun x => f (x ∘ e.symm)) := by
  refine Fintype.sum_equiv (Equiv.arrowCongr e.symm (Equiv.refl Ω)) _ _ fun x => ?_
  simp only [samples_apply,Equiv.arrowCongr_apply,Equiv.refl_apply,Function.comp_apply,
    Equiv.symm_symm]
  rw [e.prod_comp (fun i => p (x i))]
  simp [Function.comp_def]

omit [DecidableEq J] in
lemma budget_change (A : J → I → ℂ) (e : Fin n ≃ J) (hd : Budget A 0 0) :
    Budget (A ∘ e) 0 0 := by
  intro z
  have hh := hd (z ∘ e.symm)
  rw [move, ← e.sum_comp (fun j => (z ∘ e.symm) j • A j),
    ← e.sum_comp (fun j => ‖(z ∘ e.symm) j‖^2)] at hh
  simpa only [move,Function.comp_apply,Equiv.symm_apply_apply] using hh

lemma event_shift (A : J → I → ℂ) (F : (I → ℂ) → ℝ)
    (hf : Distance F) (he : 0 < ε)
    (hA : ∀ i, cnorm (A i)^2 ≤ τ) (hd : Budget A 0 0)
    (hn : Fintype.card J * fee ε τ ≤ 1) (S : (J → Ω) → Prop)
    (hs : 0 < (s.u.samples J).prob S)
    (h : ∀ z, S z → R ≤ F (move A (s.v ∘ z))) :
    R - (s.u.samples J).E (fun z => F (move A (s.v ∘ z))) ≤
      (1+ε)*√(-log ((s.u.samples J).prob S)) + 1 := by
  let e := (Fintype.equivFin J).symm
  let S' (z : Fin (Fintype.card J) → Ω) := S (z ∘ e.symm)
  have hp : (s.u.samples J).prob S = (s.u.samples _).prob S' := by
    rw [prob_E,prob_E,sample_change _ e]
  have hm (z : Fin (Fintype.card J) → Ω) :
      move A (s.v ∘ (z ∘ e.symm)) = move (A ∘ e) (s.v ∘ z) := by
    rw [move,← e.sum_comp (fun j => (s.v ∘ (z ∘ e.symm)) j • A j)]
    simp [move]
  rw [hp] at hs ⊢
  rw [sample_change _ e]
  simp_rw [hm]
  refine fin_event s (A ∘ e) _ hf he (fun i => hA (e i)) (budget_change A e hd) hn S' hs ?_
  intro z hz
  rw [← hm]
  exact h _ hz

end LogRank.TangentArity.Transport

