module
public import LogRank.TangentOptimize.Progress
public import LogRank.TangentOptimize.Spent

/-! Selection of pointwise optimizers in one common distance bin. -/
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

structure Chosen (n : ℕ) (ν η : Law X) (q : Index J)
    (b : ∀ j, A j → ℝ) (f : X → Slots A B → ℝ) (w : ℝ) : Prop where
  active : t.Active n ν q b f
  move : Change ν η (log (binCost t.H t.R t.β))
  scale : t.rad q ≤ w
  best : ∀ x, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x (f x)
  common : ∀ x, 0 < η x → bin (t.rad q) t.β w (fstMap A B q *ᵥ f x - b q)

variable {t}

lemma Active.nonneg (h : t.Active n ν q b f) {x : X} (hx : 0 < ν x) :
    0 ≤ t.value q b x (f x) :=
  (t.level_pos h.length).le.trans (h.lower x hx)

lemma Active.bounds (h : t.Active n ν q b f) {x : X} (hx : 0 < ν x) :
    vnorm (f x) ≤ t.H ∧ vnorm (t.u x - total t.F (pos q) b (f x)) ≤ 1 :=
  objective_bounds t.cost.hp (t.rad_pos q) (t.bdd _ (h.spent.ac _ hx)) (h.nonneg hx)

lemma Active.max (h : t.Active n ν q b f) :
    ∃ g, t.Active n ν q b g ∧ ∀ x, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x (g x) := by
  have hm (x : X) : ∃ y, 0 < ν x → ∀ z, t.value q b x z ≤ t.value q b x y := by
    by_cases hx : 0 < ν x
    · obtain ⟨y,hy⟩ := max_exists t.cost.hp (t.rad_pos q)
        (t.bdd x (h.spent.ac _ hx)) (h.nonneg hx)
      exact ⟨y,fun _ => hy⟩
    · exact ⟨0,fun hh => False.elim (hx hh)⟩
  choose g hg using hm
  exact ⟨g,⟨h.length,h.spent,h.centers,fun x hx => (h.lower _ hx).trans (hg x hx _)⟩,hg⟩

lemma Active.choose (h : t.Active n ν q b f) :
    ∃ g η w, t.Chosen n ν η q b g w := by
  obtain ⟨g,hg,hm⟩ := h.max
  have hh : Bdd ν (fun x => fstMap A B q *ᵥ g x - b q) (2*t.H) :=
    fun x hx => departure (fst_op A B q) (hg.bounds hx).1 (h.centers q)
  obtain ⟨η,w,hη,hw,hbin⟩ := choose_bin (t.rad_pos q) (t.rad_low q) t.costs.precision hh
  exact ⟨g,η,w,hg,hη,hw,hm,hbin⟩

end Trial

end LogRank.TangentOptimize
