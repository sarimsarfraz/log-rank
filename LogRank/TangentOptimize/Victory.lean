module
public import LogRank.TangentOptimize.Recenter

/-! A large-variance regularized bin supplies the required transport route. -/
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

local notation "y" => nextField (fstMap A B q) (b q) w f

lemma victory (hn : n < attempts J t.H) {τ : Law X}
    (hτ : Change η τ (t.K^(t.α+t.σ))) (hs : Scalar τ t.K t.α y)
    (hm : Mixed τ t.K t.α y (fun _ (_ : Unit) => 1))
    (hl : 1/400 ≤ τ.E (fun x => vnorm (y x - mean τ y)^2)) : t.wins := by
  have hf := (p.move.trans hτ).ac
  have hu : Bdd τ t.u 1 := fun x hx => t.bdd x (p.active.spent.ac x (hf x hx))
  have ha := one_le_mul_of_one_le_of_one_le
    (show (1:ℝ) ≤ J by linarith only [t.cost.jp]) (t.one q)
  have hF := (linear_op t.op t.cap (pos q) t.cost.lp.le t.cost.hp.le p.active.centers).mono
    t.cost.jr
  have hg := selected_good t.costs.base t.costs.dim t.dimV t.dimY t.cost.r_large
    t.cost.h_one t.cost.hr ha (t.cost.ar (t.cap q)) (nonlinear_op t.op t.mono q) hF
    (fst_op A B q) (p.active.centers q) (t.rad_pos q) p.scale (t.rad_low q) t.costs.precision hu
    (f := f) (fun x hx => p.active.nonneg (hf x hx)) (fun x hx => p.best x (hf x hx))
    (fun x hx => p.common x (hτ.ac x hx))
  exact ⟨τ,q,y,_,t.afford (t.spent_regular p.active.spent p.move hτ) hn,
    fun x hx => p.next_norm x (hτ.ac _ hx),hs,hm,hl,hg.valid⟩

lemma large (hn : n < attempts J t.H) (hw : 2*t.rad q < w) : t.wins ∨ t.ready (n+1) := by
  obtain ⟨τ,hτ,hs,hm⟩ := t.costs.regular y (t.dimA q) p.next_norm
  rcases le_or_gt (1/400) (τ.E (fun x => vnorm (y x - mean τ y)^2)) with hv | hv
  · exact Or.inl (p.victory hn hτ hs hm hv)
  · exact Or.inr (p.recentered hτ hw hv)

end Chosen

end Trial

end LogRank.TangentOptimize
