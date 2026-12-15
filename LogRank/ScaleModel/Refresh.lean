module
public import LogRank.ScaleModel.Regular

/-! Simultaneous scalar and paired tests on the current support. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer
open scoped ComplexOrder ComplexConjugate


variable {X U H I : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype I]
  {K D a b i : ℝ} {L : ℕ} {μ : Law X}

structure RegBudget (K D a b i : ℝ) (L : ℕ) : Prop where
  hK : 2 ≤ K
  hD : 1 ≤ D
  ha : 0 < a
  hab : a < b
  hb : b ≤ 1
  large : (2+log (2+i)+log (2*D)+1/(b-a))^L ≤ log K

lemma RegBudget.mono {j : ℝ} (h : RegBudget K D a b i L)
    (hj : 0 ≤ j) (hi : j ≤ i) : RegBudget K D a b j L := by
  refine ⟨h.hK,h.hD,h.ha,h.hab,h.hb,?_⟩
  have hd := h.hD
  have hb := h.hab
  refine le_trans ?_ h.large
  gcongr
  exact add_nonneg (add_nonneg (add_nonneg (by norm_num)
    (log_nonneg (by linarith only [hj]))) (log_nonneg (by linarith only [hd]))) (by positivity)

structure Paired {V : I → Type} [∀ i, Fintype (V i)] (μ : Law X) (K a : ℝ)
    (u : ∀ i, X → V i → ℝ) : Prop where
  scalar : ∀ i, Scalar μ K a (u i)
  mixed : ∀ i j, Mixed μ K a (u i) (u j)
  linear : ∀ i, Mixed μ K a (u i) (fun _ (_ : Unit) => 1)

lemma refresh {V : I → Type} [∀ i, Fintype (V i)] (h : Regularization L)
    (hb : RegBudget K D a b i L) (hi : (Fintype.card I:ℝ) ≤ i)
    (hd : ∀ i, (Fintype.card (V i):ℝ) ≤ K^D)
    {u : ∀ i, X → V i → ℝ} (hu : ∀ i, Bdd μ (u i) 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Paired ν K a u := by
  obtain ⟨ν,hn,hs,hm,hl⟩ := h hb.hK hb.hD hb.ha hb.hab hb.hb
    (hb.mono (by positivity) hi).large hd μ u
    (fun i x hx => (hu i x hx).trans (by norm_num))
  exact ⟨ν,hn,hs,hm,hl⟩

lemma refresh_one (h : Regularization L) (hb : RegBudget K D a b i L) (hi : 1 ≤ i)
    (hd : (Fintype.card U:ℝ) ≤ K^D) {u : X → U → ℝ} (hu : Bdd μ u 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a u ∧
      Mixed ν K a u (fun _ (_ : Unit) => 1) := by
  obtain ⟨ν,hn,hh⟩ := refresh (I := Unit) (V := fun _ => U) (u := fun _ => u) h hb
    (by simpa using hi) (fun _ => hd) (fun _ => hu)
  exact ⟨ν,hn,hh.scalar (),hh.linear ()⟩

lemma refresh_three (h : Regularization L) (hb : RegBudget K D a b i L) (hi : 3 ≤ i)
    (hd : (Fintype.card U:ℝ) ≤ K^D) (hd' : (Fintype.card H:ℝ) ≤ K^D)
    {u : X → U → ℝ} {z v : X → H → ℝ} (hu : Bdd μ u 1)
    (hz : Bdd μ z 1) (hv : Bdd μ v 1) :
    ∃ ν, Shift μ ν (K^b) ∧ Scalar ν K a u ∧
      Scalar ν K a z ∧ Mixed ν K a z v := by
  let V := fun i : Option Bool => Option.elim i U (fun _ => H)
  let fi : ∀ i, Fintype (V i) := by
    rintro (_|i) <;> simp only [V,Option.elim_some,Option.elim_none] <;> infer_instance
  let t : ∀ i, X → V i → ℝ := fun i => match i with
    | none => u
    | some false => z
    | some true => v
  have hdV : ∀ i, (Fintype.card (V i):ℝ) ≤ K^D := by
    rintro (_|i)
    · exact hd
    · exact hd'
  have ht : ∀ i, Bdd μ (t i) 1 := by
    rintro (_|(_|_))
    · exact hu
    · exact hz
    · exact hv
  obtain ⟨ν,hn,hh⟩ := refresh (V := V) (u := t) h hb (by simpa using hi) hdV ht
  exact ⟨ν,hn,hh.scalar none,hh.scalar (some false),hh.mixed (some false) (some true)⟩

end LogRank.ScaleModel
