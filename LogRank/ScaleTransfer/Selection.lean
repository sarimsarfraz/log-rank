module

public import LogRank.ScaleTransfer.Restriction
public import LogRank.ScaleTransfer.Fixed

/-!
# Termination and the fixed second input

Every restriction keeps a probability law and a uniform upper bound
on the remaining potential, including its cumulative decrease. The
nonnegative potential contradicts the bound after the prescribed
number of rounds.
-/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {K D R e τ F d : ℝ} {S J u q n : ℕ}
variable {H G P X : Type} [Fintype H] [Fintype G] [Fintype P] [Fintype X]
  {W : P → Type} [∀ i, Fintype (W i)]
  {N : Gauge (∀ i, W i)} {Y : Gauge G} {C : Matrix (∀ i, W i) (H × G) ℝ}
  {l l' : Family G} {Z : H × G → ℝ}
variable {μ ν : Law X} {v : X → H → ℝ} {y : X → G → ℝ}
  {w : X → ∀ i, W i → ℝ} {k : ℕ}
  {c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S}

theorem Regime.stop (r : Regime K D R e τ F d S J u (Fintype.card P) selectionPower)
    (o : Operators N Y C K D R S)
    (hcase : R < levelScore τ F (J+1) ∨ Hilbert N Y)
    (hv : ∀ x, 0 < μ x → vnorm (v x) ≤ 1)
    (hy : ∀ x, 0 < μ x → Y.adm (y x))
    (hw : ∀ x, N.adm (product (w x)))
    (hs : ∀ x, 0 < μ x → τ ≤ |product (w x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))|) :
    ¬ Rare μ N Y C v K e d := by
  intro h
  have hh (x) := r.cover_exists o.left o.right (o.witness r.radius.le (hw x))
  let c : ∀ x, Cover (Cᵀ *ᵥ product (w x)) τ S := fun x => Classical.choice (hh x)
  have hi (m : ℕ) (hm : m ≤ rounds S) :
      ∃ ν l, r.Stage μ ν N Y C v c m l := by
    induction m with
    | zero => exact ⟨μ,∅,r.start o hv (fun x _ => hw x) c⟩
    | succ m ih =>
      have hm' : m ≤ rounds S := (Nat.le_succ m).trans hm
      obtain ⟨ν,l,st⟩ := ih hm'
      exact r.restrict o hcase hy (fun x _ => hw x) hs h hm' st
  obtain ⟨ν,l,st⟩ := hi (rounds S) le_rfl
  obtain ⟨x,hx⟩ := ν.exists_pos
  exact r.enough_rounds.not_ge
    ((le_add_of_nonneg_left (r.aggregate_nn N Y C l (c x))).trans (st.spent x hx))

theorem fixed : Fixed := by
  intro X H G P _ _ _ _ W _ S J u K D R e τ F d μ Y N C v y w r o hcase hdata
  obtain ⟨x₀,hx₀⟩ := μ.exists_pos
  let w' := fun x => if 0 < μ x then w x else w x₀
  have hw (x) : N.adm (product (w' x)) := by
    unfold w'
    split
    next hx => exact (hdata x hx).2.2.1
    exact (hdata x₀ hx₀).2.2.1
  have hs (x) (hx : 0 < μ x) :
      τ ≤ |product (w' x) ⬝ᵥ (C *ᵥ prodVec (v x) (y x))| := by
    rw [show w' x = w x from ite_eq_left hx]
    exact (hdata x hx).2.2.2
  have h := r.stop o hcase (fun x hx => (hdata x hx).1)
    (fun x hx => (hdata x hx).2.1) hw hs
  unfold Rare at h
  push Not at h
  exact h

#print axioms fixed

end LogRank.ScaleTransfer.Coord
