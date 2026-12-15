module
public import LogRank.TangentStates.Posterior
public import LogRank.TangentStates.Plan

/-! The rare-effect estimate at any parameters satisfying the explicit inequalities. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentStates
open Entropy PowersEntropy SongZhang SongZhang.Gram CubePower Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ : Type} [Fintype X] [Fintype ι] [Fintype κ]
  [DecidableEq ι] [DecidableEq κ] {μ : Law X}

theorem Plan.run {k R M α : ℝ} {m : ℕ} (h : Plan k R M α m)
    (a : Signal μ ι) (b : Signal μ κ) (hm : 0 < m)
    (hu : log (Fintype.card ι:ℝ) ≤ R) (hv : log (Fintype.card κ:ℝ) ≤ m*R)
    (hc : a.ensemble.Cap 2 1 k) :
    Rare (a.prod b).ensemble.state (a.independent b).ensemble.state M α := by
  intro Q hq he
  by_contra! hh
  let f := a.v
  let v := b.v
  let Ω := a.ensemble.state.A
  let u := fun x => quad Q (pairVec (f x) (v x))
  let t := fun z => (fixRight Q (v z) * Ω).trace
  let S := fun x => h.τ ≤ u x ∧ t x ≤ h.r
  have hs : h.τ ≤ μ.prob S := by
    refine event_large h.ht.le h.hr ?_ ?_ ?_ ?_
    · intro x hx
      exact (hq.le _).trans_eq ((a.prod b).unit x hx)
    · intro x hx
      exact psd_pair (hq.fixRight (b.unit x hx)).1 a.ensemble.state.psd
    · exact (h.signal.trans hh.le).trans_eq ((a.prod b).ensemble.mean_test Q).symm
    · exact (independent a b Q).le.trans (he.trans h.cost)
  have hs' := h.ht.trans_le hs
  have hS (x) (hx : 0 < μ.condition S x) := ((μ.condition_pos_iff _ hs' _).mp hx).2
  have hf (x) (hx : 0 < μ.condition S x) : f x ⬝ᵥ f x ≤ 1 :=
    (a.unit x (event_ac μ S x hx)).le
  have hw (x) (hx : 0 < μ.condition S x) : v x ⬝ᵥ v x = 1 :=
    b.unit x (event_ac μ S x hx)
  let c : Signal (μ.condition S) ι :=
    ⟨fun x => direction (response Q f v x),fun x hx => direction_unit
      (response_bounds hq h.ht (hf x hx) (hw x hx) (hS x hx).1).1⟩
  obtain ⟨B,hB,hprice,hbal⟩ := c.select h.hp.le
  have hb := hprice.trans (mul_le_mul_of_nonneg_left hu h.hp.le)
  exact h.excess.not_ge (obstruction hq f v a.ensemble.state.psd h.hp h.hg h.ht
    h.he h.he' h.hn h.hn' hm hu hv
    (fun x hx => hf x (event_ac _ B _ hx)) (fun x hx => hw x (event_ac _ B _ hx))
    (fun x hx => (hS x (event_ac _ B _ hx)).1) (fun x hx => (hS x (event_ac _ B _ hx)).2)
    (c.onEvent B) (fun _ => rfl) hbal
    (cap_selected a hc h.ht h.hd hs hB hb h.shift h.error) h.reference)

end LogRank.TangentStates
