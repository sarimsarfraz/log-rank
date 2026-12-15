module
public import LogRank.Heat.Asymmetric
public import LogRank.Heat.WeakSpec

/-!
# Weak observations give short lists of shifts

Under a product input law, an arbitrary list omitting one input is
independent of that input. The dissipation bound therefore applies to
every proposed shift. Only the realized shift on the retained event
needs to satisfy the initial divergence bound.
-/

@[expose] public section
noncomputable section
namespace LogRank
open Finset Real
open scoped Classical

namespace Entropy.Law
variable {A : Type} [Fintype A] (p : Law A)

/-- All outcomes with mass at least the given threshold. -/
def heavy (r : ℝ) := univ.filter (fun a => r ≤ p a)

@[simp] theorem mem_heavy {a : A} {r : ℝ} : a ∈ p.heavy r ↔ r ≤ p a := by
  simp [heavy]

theorem heavy_card {r : ℝ} (hr : 0 < r) : ((p.heavy r).card:ℝ) ≤ r⁻¹ := by
  rw [← one_div,le_div_iff₀ hr]
  have h : (p.heavy r).card * r ≤ ∑ a ∈ p.heavy r, p a := by
    simpa using sum_le_sum (s := p.heavy r) (fun a ha => (mem_heavy p).mp ha)
  exact h.trans ((sum_le_univ_sum_of_nonneg p.nn).trans_eq p.total)

end Entropy.Law

namespace Heat
open Entropy Entropy.Law

variable {G I Ω : Type} [Fintype G] [AddCommGroup G] [Fintype I]
    [DecidableEq I] [Fintype Ω] {η : Law G} (μ : Law Ω)
    (X : Ω → I → G) (A : Ω → G)

/-- Possible values when the i-th conditional test succeeds. This
list is a function of the tuple with position i removed. -/
def candidates (K : ℝ) (i : I) (x : I → G) : Finset G :=
  ((μ.condition (fun y => view X (univ.erase i) y = fun j : univ.erase i => x j)).push A).heavy
    (K ^ (-(1/50:ℝ)))

omit [AddCommGroup G] in
theorem candidates_update (K : ℝ) (i : I) (x : I → G) (a : G) :
    candidates μ X A K i (Function.update x i a) = candidates μ X A K i x := by
  have he : (fun j : univ.erase i => Function.update x i a j) =
      (fun j : univ.erase i => x j) := by
    funext j
    rw [Function.update_of_ne (mem_erase.mp j.property).1]
  unfold candidates
  rw [he]

omit [AddCommGroup G] in
theorem candidates_card {K : ℝ} (hK : 0 < K) (i : I) (x : I → G) :
    ((candidates μ X A K i x).card:ℝ) ≤ K ^ (1/50:ℝ) := by
  unfold candidates
  refine (heavy_card _ (by positivity)).trans_eq ?_
  rw [rpow_neg hK.le,inv_inv]

omit [AddCommGroup G] in
theorem weak_iff {K : ℝ} {i : I} {x : Ω} :
    weak μ X A K i x ↔ A x ∈ candidates μ X A K i (X x) :=
  (mem_heavy _).symm

namespace Kernel
variable (W : Kernel η) (T : Grid) {n : ℕ} {E : Ω → Prop}

def avgDefect (n : ℕ) (h a : G) : ℝ :=
  T.law.E (fun u => W.defect (n*T.time u) h a)

theorem avgDefect_nn (n : ℕ) (h a : G) : 0 ≤ W.avgDefect T n h a :=
  T.law.E_nonneg fun _ => abs_nonneg _

theorem avgDefect_le (hn : 1 ≤ n) (h : G) :
    η.E (W.avgDefect T n h) ≤ T.err (W.D 1 h) := by
  unfold avgDefect
  rw [E_comm]
  exact W.additivity_mul T h hn

/-- Apply the reference estimate to a list independent of position i,
paying the size of the list and the inverse event probability. -/
theorem list_estimate {ν : Law G} (hn : 1 ≤ n) (hX : μ.push X = ν.samples I)
    (hdom : ∀ a, ν a ≤ 2 * η a) (i : I)
    {C R d : ℝ} (hc : 0 < C) (he : C⁻¹ ≤ μ.prob E) (hd : 0 ≤ d)
    (H : Ω → G) (L : (I → G) → Finset G)
    (hL : ∀ x a, L (Function.update x i a) = L x) (hr : ∀ x, ((L x).card:ℝ) ≤ R)
    (hg : ∀ x, 0 < μ x → E x → H x ∈ L (X x) ∧ W.D 1 (H x) ≤ d) :
    (μ.condition E).E (fun x => W.avgDefect T n (H x) (X x i)) ≤
      C * (R * (2 * T.err d)) := by
  let S (x : I → G) := (L x).filter fun h => W.D 1 h ≤ d
  let B (x : I → G) := ∑ h ∈ S x, W.avgDefect T n h (x i)
  have hp : 0 < μ.prob E := (inv_pos.mpr hc).trans_le he
  have hd' : ∀ x, μ.condition E x ≤ C * μ x := by
    intro x
    refine (μ.condition_dom _ hp x).trans (mul_le_mul_of_nonneg_right ?_ (μ.nn _))
    exact (inv_le_comm₀ hp hc).mpr he
  calc
    _ ≤ (μ.condition E).E (fun x => B (X x)) := by
      refine (μ.condition E).E_mono fun x hx => ?_
      obtain ⟨hx,hE⟩ := (μ.condition_pos_iff _ hp x).mp hx
      exact single_le_sum (f := fun h => W.avgDefect T n h (X x i))
        (fun _ _ => W.avgDefect_nn _ _ _ _) (mem_filter.mpr (hg x hx hE))
    _ ≤ C * μ.E (fun x => B (X x)) := (μ.condition E).E_dom μ hd'
      (fun _ => sum_nonneg fun _ _ => W.avgDefect_nn _ _ _ _)
    _ ≤ C * (R * (2 * T.err d)) := by
      rw [← E_push μ X B,hX,← tensor_const,E_tensor_update _ i]
      refine mul_le_mul_of_nonneg_left (E_le_of_forall_le _ fun x _ => ?_) hc.le
      have hs (a : G) : S (Function.update x i a) = S x := by unfold S; rw [hL]
      dsimp only [B]
      simp only [hs,Function.update_self]
      rw [E_sum_finset]
      calc
        _ ≤ ∑ _ ∈ S x, 2 * T.err d := by
          refine sum_le_sum fun h hh => ?_
          exact (ν.E_dom η hdom (W.avgDefect_nn T n h)).trans
            (mul_le_mul_of_nonneg_left
              ((W.avgDefect_le T hn h).trans (T.err_mono (mem_filter.mp hh).2)) zero_le_two)
        _ ≤ R * (2 * T.err d) := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr (card_filter_le _ _)).trans (hr x))
            (mul_nonneg zero_le_two (T.err_nn hd))

end Kernel
end Heat
end LogRank
