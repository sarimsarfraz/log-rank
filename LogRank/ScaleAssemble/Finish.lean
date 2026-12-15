module
public import LogRank.ScaleAssemble.Phase
public import LogRank.ScaleProduct.Main

/-! The complex output criterion after fixing the second input. -/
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

variable {M : Gauge (∀ i, S i)} {A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ}
  {F : J → Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ} {G : J → Gauge U}
  {t : X → ∀ i, S i → ℝ} {y : U → ℝ} {d : ℝ}

def Valid (M : Gauge (∀ i, S i)) (f : ∀ j, W j → ℂ) (g : ∀ i, S i → ℂ) : Prop :=
  (∀ j, cnorm (f j) ≤ 1) ∧ (∀ i, cnorm (g i) ≤ 1) ∧ M.admC (product g)

def Goal (μ : Law X) (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (N : Gauge U) (M : Gauge (∀ i, S i)) (v : X → V → ℝ) (K d : ℝ) : Prop :=
  ∃ (ν : Law X) (u' : U → ℝ) (w' : X → ∀ j, W j → ℂ) (t' : X → ∀ i, S i → ℂ),
    Change μ ν (K^(base/2)) ∧ N.adm u' ∧
    (∀ x, 0 < ν x → Valid M (w' x) (t' x)) ∧
    (∀ j, Stable ν K (fun x => w' x j)) ∧ Stable ν K (fun x => product (t' x)) ∧
    d < ‖ScaleCuts.witness ν A v u' w' t'‖

def Detected (A : Matrix ((∀ j, W j) × (∀ i, S i)) (V × U) ℝ)
    (M : Gauge (∀ i, S i)) (x : V → ℝ) (y : U → ℝ) (d : ℝ) : Prop :=
  ∃ (f : ∀ j, W j → ℂ) (g : ∀ i, S i → ℂ),
    Valid M f g ∧ 6*d < ‖value A x y f (product g)‖

lemma get_direction
    (h : exp (-(K^(base/3))) < μ.prob (fun x => Detected A M (v x) y d)) :
    ∃ (ν : Law X) (q : ℂ) (f : X → ∀ j, W j → ℂ) (g : X → ∀ i, S i → ℂ),
      Change μ ν (K^(base/3)+4) ∧ ‖q‖ = 1 ∧
      ∀ x, 0 < ν x → Valid M (f x) (g x) ∧
        3*d ≤ project q (value A (v x) y (f x) (product (g x))) := by
  let Y := (∀ j, W j → ℂ) × (∀ i, S i → ℂ)
  let P (_ : X) (p : Y) := Valid M p.1 p.2
  let z (x : X) (p : Y) := value A (v x) y p.1 (product p.2)
  have hh : exp (-(K^(base/3))) < μ.prob (fun x => ∃ p, P x p ∧ 6*d < ‖z x p‖) := by
    refine h.trans_le (μ.prob_mono fun x hx => ?_)
    obtain ⟨f,g,hfg,hh⟩ := hx
    exact ⟨(f,g),hfg,hh⟩
  obtain ⟨ν,q,p,hν,hq,hp⟩ := select_phase P z hh
  exact ⟨ν,q,fun x => (p x).1,fun x => (p x).2,hν,hq,hp⟩

theorem Family.finish (h : Family μ v u w (low t) K a base P Q κ A F G)
    (hp : RegularProducts L) (hk : 2 ≤ K) (hD : 1 ≤ D)
    (hl : (2 + D + Fintype.card J)^L ≤ log K)
    (hn : Nonempty ((∀ j, W j) × (∀ i, S i)))
    (hi : (Fintype.card ((∀ j, W j) × (∀ i, S i)):ℝ) ≤ K^D)
    (hc : K^(base/3) + (K^(base/3)+4) + K^(base/8) ≤ K^(base/2))
    (hd : 0 < d) (he : Fintype.card J * (19*κ) ≤ d)
    (hν : Change μ ν (K^(base/3))) (hy : N.adm y) (hg : ∀ j, (G j).adm y)
    (hs : exp (-(K^(base/3))) < ν.prob (fun x => Detected (subtractor A F) M (v x) y d)) :
    Goal μ A N M v K d := by
  obtain ⟨ρ,q,f,r,hρ,hq,hr⟩ := get_direction hs
  let g := fun x => product (r x)
  have hb : ∀ x, 0 < ρ x → (∀ j, cnorm (f x j) ≤ 1) ∧ cnorm (g x) ≤ 1 := by
    intro x hx
    exact ⟨(hr x hx).1.1,(hr x hx).1.2.2.1⟩
  obtain ⟨η,hη,hf,ht,hm⟩ := hp hk hD hl hn hi ρ f g hb
  have hη' := ((hν.trans hρ).trans hη).mono hc
  refine ⟨η,y,f,r,hη',hy,fun x hx => (hr x (hη.ac x hx)).1,hf,ht,?_⟩
  exact h.recover (f := f) (g := g) hη' hg
    (fun x hx => (hb x (hη.ac x hx)).1) (fun x hx => (hb x (hη.ac x hx)).2)
    hm hq hd he (fun x hx => (hr x (hη.ac x hx)).2)

end LogRank.ScaleAssemble
