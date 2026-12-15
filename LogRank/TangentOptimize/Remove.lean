module
public import LogRank.TangentOptimize.Choose

/-! The small-bin branch freezes one nonlinear group. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {J : ℕ} {A B : Index J → Type} [∀ j, Fintype (A j)] [∀ j, Fintype (B j)]

namespace Trial
variable (t : Trial X Y A B) {n k : ℕ} {ν η : Law X} {q : Index J}
  {b : ∀ j, A j → ℝ} {f : X → Slots A B → ℝ}

namespace Chosen
variable {t} {w : ℝ} (p : t.Chosen n ν η q b f w)
include p

lemma next_length : J ≤ n+1+(pos q-1) := by
  have := p.active.length
  have := le_pos q
  omega

lemma freeze (hs : w ≤ 2*t.rad q) (x : X) (hx : 0 < η x) :
    t.level (n+1) (pos q-1) + debit J t.s ≤
      baseline (t.u x) (total t.F (pos q - 1) b (f x)) (f x) t.H := by
  have hx' := p.move.ac x hx
  obtain ⟨hf,hh⟩ := p.active.bounds hx'
  have hd := (p.common x hx).small p.scale (t.rad_pos q) hs t.costs.precision'
  have hz := freeze_bound (t.op q) hf (t.rad_pos q) hd
  have h := t.cost.drop (x := f x) (t.one q) hh hz
  have h' : t.level n (pos q) ≤ baseline (t.u x) (total t.F (pos q) b (f x)) (f x) t.H :=
    (p.active.lower _ hx').trans (objective_le (t.rad_pos q))
  rw [t.level_down n (by have := le_pos q; omega)]
  linarith only [h,h']

lemma smaller (hs : w ≤ 2*t.rad q) (hn : n < attempts J t.H) :
    2 ≤ pos q-1 := by
  by_contra hc
  have hq : pos q-1 = 1 := by have := le_pos q; omega
  have he := t.ext η (t.afford (t.spent_bin p.active.spent p.move) hn)
  have hf : Bdd η f t.H := fun x hx => (p.active.bounds (p.move.ac x hx)).1
  apply final_impossible t.cost.count t.cost.hp t.cost.pos p.active.centers hf he
  intro x hx
  have hh := (t.level_low p.next_length).trans
    ((le_add_of_nonneg_right t.cost.debit_pos.le).trans ((p.freeze hs x hx).trans baseline_le))
  rw [hq] at hh
  exact hh

lemma remove (hs : w ≤ 2*t.rad q) (hn : n < attempts J t.H) :
    t.ready (n+1) := by
  let r : Index J := ⟨⟨pos q-1,by have := pos_le q; omega⟩,p.smaller hs hn⟩
  refine ⟨η,r,b,f,p.next_length,t.spent_bin p.active.spent p.move,p.active.centers,?_⟩
  intro x hx
  have hf := (p.active.bounds (p.move.ac x hx)).1
  have hv := departure (fst_op A B r) hf (p.active.centers r)
  have hc := t.cost.charge_bound (t.rad_pos r) (t.rad_low r) hv
  exact le_sub_iff_add_le.mpr ((add_le_add le_rfl hc).trans (p.freeze hs x hx))

end Chosen

end Trial

end LogRank.TangentOptimize
