module
public import LogRank.ScaleAssemble.Gauge

/-! Conditioning on a large residual and the simultaneous validity of every test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleAssemble
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleTransfer.Coord ScaleSlice ScaleCuts ScaleWeight ScaleProduct
open ScaleAlgebra (push push_apply push_mul_apply push_gram)

variable {X V U I J H : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype I] [Fintype J]
  [Fintype H] {W : J → Type} [∀ j, Fintype (W j)]
  {S : I → Type} [∀ i, Fintype (S i)]
  {μ ν : Law X} {u : X → U → ℝ} {v : X → V → ℝ} {w : X → ∀ j, W j → ℝ}
  {s : X → H → ℝ} {A : Matrix ((∀ j, W j) × H) (V × U) ℝ}
  {N : Gauge U} {M : Gauge H}
  {K a b c B D P R Q T κ τ ξ ε : ℝ} {L : ℕ}

variable {F : J → Matrix ((∀ j, W j) × H) (V × U) ℝ} {G : J → Gauge U}

lemma condition_large {r t : ℝ} {f : X → ℝ} {E : X → Prop}
    (ht : 0 < τ) (hq : 0 < Q) (hb : Q * (exp (-r) + t) ≤ τ/4)
    (h : 3*τ/4 ≤ |μ.E f|) (hf : ∀ x, 0 < μ x → |f x| ≤ Q)
    (he : μ.prob (fun x => ¬ E x) ≤ t) :
    ∃ ν : Law X, Change μ ν r ∧ ∀ x, 0 < ν x → E x ∧ τ/2 ≤ |f x| := by
  let P x := E x ∧ τ/2 ≤ |f x|
  apply condition_on (P := P)
  by_contra! hn
  have hg : μ.prob (fun x => τ/2 < |f x|) < exp (-r) + t := by
    apply lt_of_le_of_lt _ ((prob_union μ P (fun x => ¬ E x)).trans_lt (add_lt_add_of_lt_of_le hn he))
    exact μ.prob_mono fun x hx => or_iff_not_imp_right.mpr fun hg => ⟨not_not.mp hg,hx.le⟩
  have hu := (h.trans ((μ.abs_E_le f).trans (tail_bound (by linarith : 0 ≤ τ/2) hf)))
  linarith only [hu,hb,mul_lt_mul_of_pos_left hg hq]

lemma product_bdd {r : X → V → ℝ} {s : X → U → ℝ} (hr : Bdd μ r 1) (hs : Bdd μ s 1) :
    Bdd μ (fun x => prodVec (r x) (s x)) 1 := by
  intro x hx
  rw [vnorm_prod]
  exact (mul_le_of_le_one_right (vnorm_nn _) (hs x hx)).trans (hr x hx)

def rawPair (A : Matrix ((∀ j, W j) × H) (V × U) ℝ) (v : X → V → ℝ)
    (u : X → U → ℝ) (w : X → ∀ j, W j → ℝ) (s : X → H → ℝ) (x : X) :=
  prodVec (product (w x)) (s x) ⬝ᵥ (A *ᵥ prodVec (v x) (u x))

lemma Family.condition (h : Family μ v u w s K a b P Q κ A F G)
    (ht : 0 < τ) (hq : 0 < Q)
    (hb : Q * (exp (-(K^(b/3))) + Fintype.card J * exp (-(K^(b/2)))) ≤ τ/4)
    (he : 3*τ/4 ≤ |common μ (subtractor A F) v u (fun x => product (w x)) s|)
    (hv : Bdd μ v 1) (hu : ∀ x, 0 < μ x → N.adm (u x))
    (hw : ∀ x, 0 < μ x → ∀ j, vnorm (w x j) ≤ 1) (hs : Bdd μ s 1)
    (hA : Op (subtractor A F) Q) :
    ∃ ν : Law X, Change μ ν (K^(b/3)) ∧ ∀ x, 0 < ν x →
      (bundle N G).adm (u x) ∧ τ/2 ≤ |rawPair (subtractor A F) v u w s x| := by
  have hw' : Bdd μ (fun x => product (w x)) 1 := fun x hx => product_unit (hw x hx)
  have hu' : Bdd μ u 1 := fun x hx => (hu x hx).1
  exact condition_large (f := rawPair (subtractor A F) v u w s) ht hq hb he
    (ScaleSigns.test_bound hA (product_bdd hw' hs) (product_bdd hv hu')) (h.failure hu)

end LogRank.ScaleAssemble
