module
public import LogRank.CubePower.Signals

/-! Discarding registers and adding blocks of copies. -/
@[expose] public section
noncomputable section
namespace LogRank.CubePower
open Entropy PowersEntropy SongZhang SongZhang.Gram Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X ι κ τ σ : Type} [Fintype X] [Fintype ι] [Fintype κ] [Fintype τ] [Fintype σ]
  {μ : Law X}


namespace Signal

lemma forget (a : Signal μ (ι × κ)) (b : Signal μ κ) (u : X → ι → ℝ)
    (hu : ∀ x, 0 < μ x → u x ⬝ᵥ u x = 1)
    (he : ∀ x i j, a.v x (i,j) = u x i * b.v x j) :
    a.ensemble.state.marginal = b.ensemble.state := by
  apply State.ext
  ext j k
  change (∑ i, a.ensemble.state.A (i,j) (i,k)) = _
  simp only [Ensemble.state_apply,ensemble,he]
  rw [← Law.E_sum]
  refine μ.E_congr fun x hx => ?_
  calc
    _ = ∑ i, (u x i * u x i) * (b.v x j * b.v x k) := sum_congr rfl fun i _ => by ring
    _ = _ := by rw [← Finset.sum_mul,← dotProduct,hu x hx,one_mul]

def pull (b : Signal μ κ) (e : ι ≃ κ) : Signal μ ι where
  v x i := b.v x (e i)
  unit x hx := (Equiv.sum_comp e (fun j => b.v x j * b.v x j)).trans (b.unit x hx)

lemma pull_state (b : Signal μ κ) (e : ι ≃ κ) :
    (b.pull e).ensemble.state = b.ensemble.state.pull e :=
  Ensemble.state_pull (b.pull e).ensemble b.ensemble e rfl fun _ _ => rfl

def across (m n : ℕ) (ι κ : Type) := (Fin m → ι) × (Fin n → κ)

variable (a : Signal μ ι) (b : Signal μ κ) (c : Signal μ τ)

def blocks (m n : ℕ) := (a.copies m).prod (b.copies n)

def join (ι κ : Type) (m n r s : ℕ) :
    ((Fin m → ι) × (Fin n → κ)) × ((Fin r → ι) × (Fin s → κ)) ≃
      ((Fin (m+r) → ι) × (Fin (n+s) → κ)) :=
  (Equiv.prodProdProdComm _ _ _ _).trans
    ((Fin.appendEquiv m r).prodCongr (Fin.appendEquiv n s))

lemma joined (m n r s : ℕ) (x : X)
    (i : ((Fin m → ι) × (Fin n → κ)) × ((Fin r → ι) × (Fin s → κ))) :
    ((a.blocks b m n).prod (a.blocks b r s)).v x i =
      (a.blocks b (m+r) (n+s)).v x (join ι κ m n r s i) := by
  change _ = (∏ k : Fin (m+r), a.v x (Fin.append i.1.1 i.2.1 k)) *
    (∏ k : Fin (n+s), b.v x (Fin.append i.1.2 i.2.2 k))
  rw [Fin.prod_univ_add,Fin.prod_univ_add (a := n)]
  simp only [Fin.append_left,Fin.append_right]
  exact mul_mul_mul_comm _ _ _ _

variable [DecidableEq ι] [DecidableEq κ] [DecidableEq τ]

lemma II_pull (e : τ ≃ ι) :
    (a.pull e).II b = a.II b := by
  rw [II,II,H_pull (a.pull e) a e (fun _ _ => rfl),
    H_pull _ (a.prod b) (e.prodCongr (Equiv.refl κ)) (fun _ _ => rfl)]

theorem discard : a.II b ≤ (c.prod a).II b := by
  let e := (Equiv.prodAssoc τ ι κ).symm
  have ht := State.rel_dpi (State.pull_ac _ _ e ((c.prod a).ac b))
  rw [State.pull_rel,rel_eq,← pull_state,← pull_state] at ht
  have hf := forget ((((c.prod a).prod b).pull e)) (a.prod b) c.v c.unit
    (fun x i j => mul_assoc _ _ _)
  have hg := forget (((c.prod a).independent b).pull e) (a.independent b)
    (fun f => c.v (f true)) (fun f hf => c.unit _ (Law.tensor_pos _ hf true))
    (fun x i j => mul_assoc _ _ _)
  rw [hf,hg,rel_eq] at ht
  exact ht

def S (m n : ℕ) : ℝ := (a.blocks b m n).H

lemma S_mono (m n r s : ℕ) :
    a.S b m n + a.S b r s ≥ a.S b (m+r) (n+s) := by
  have h := (a.blocks b m n).nonneg (a.blocks b r s)
  rw [II,H_pull _ _ (join ι κ m n r s) (a.joined b m n r s)] at h
  exact sub_nonneg.mp h

lemma S_II (m n r s : ℕ) :
    (a.blocks b m n).II (a.blocks b r s) =
      a.S b m n + a.S b r s - a.S b (m+r) (n+s) := by
  rw [II,H_pull _ _ (join ι κ m n r s) (a.joined b m n r s)]
  rfl

lemma S_more (m n r s i j : ℕ) :
    a.S b m n + a.S b r s - a.S b (m+r) (n+s) ≤
      a.S b (i+m) (j+n) + a.S b r s - a.S b (i+m+r) (j+n+s) := by
  rw [← S_II,← S_II]
  have ht := discard (a.blocks b m n) (a.blocks b r s) (a.blocks b i j)
  have he : (a.blocks b i j).prod (a.blocks b m n) =
      (a.blocks b (i+m) (j+n)).pull (join ι κ i j m n) := by
    have eq (x) : ((a.blocks b i j).prod (a.blocks b m n)).v x =
        ((a.blocks b (i+m) (j+n)).pull (join ι κ i j m n)).v x :=
      funext (a.joined b i j m n x)
    have ext {ι : Type} [Fintype ι] {u v : Signal μ ι} (h : u.v = v.v) : u = v := by
      cases u; cases v; congr
    exact ext (funext eq)
  rw [he,II_pull] at ht
  exact ht

end Signal
end LogRank.CubePower
