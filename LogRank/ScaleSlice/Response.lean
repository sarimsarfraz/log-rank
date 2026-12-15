module
public import LogRank.ScaleSlice.Size

/-! Regularization on a finite collection of bad points gives a detecting test. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleSlice
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker


open ScaleModel ScaleTransfer ScaleCuts ScaleSigns

variable {X I J S : Type} [Fintype X] [Fintype I] [Fintype J] [Fintype S]
  {μ ν : Law X} {u : X → J → ℝ} {v : X → I → ℝ} {F : S → Matrix I J ℝ}
  {a K D B R c b p T : ℝ} {n L : ℕ}

structure Setting (F : S → Matrix I J ℝ) (K a B D R T : ℝ) (L : ℕ) : Prop where
  room : Room K a B
  a_small : 2*a ≤ 1
  one : 1 ≤ D
  dim : D ≤ B
  size : 4 ≤ R
  log_le : log R ≤ B
  lower : 1 ≤ T
  upper : T ≤ K^(a/64)
  ran : (Fintype.card I : ℝ) ≤ K^D
  dom : (Fintype.card J : ℝ) ≤ K^D
  margin : (2 + log (2+2) + log (2*D) + 1/a)^L ≤ log K
  bounded : Bounded F R
  left : SquareSum F ((R*T)^2)
  right : SquareSum (fun s => (F s)ᵀ) ((R*T)^2)

namespace Setting
variable (h : Setting F K a B D R T L)

include h in
lemma pair (g : Regularization L) (hu : Bdd μ u 1) (hv : Bdd μ v 1) :
    ∃ ν : Law X, Change μ ν (K^(2*a)) ∧ Mixed ν K a v u := by
  let U : Bool → Type := Bool.rec (motive := fun _ => Type) I J
  let finU : ∀ i : Bool, Fintype (U i) := Bool.rec (motive := fun i => Fintype (U i))
    (inferInstanceAs (Fintype I)) (inferInstanceAs (Fintype J))
  let w : ∀ i, X → U i → ℝ := Bool.rec (motive := fun i => X → U i → ℝ) v u
  have hc : ∀ i : Bool, (Fintype.card (U i) : ℝ) ≤ K^D := by
    intro i
    cases i
    · exact h.ran
    · exact h.dom
  have hw : ∀ (i : Bool) x, 0 < μ x → vnorm (w i x) ≤ 2 := by
    intro i x hx
    cases i
    · exact (hv x hx).trans (by norm_num)
    · exact (hu x hx).trans (by norm_num)
  have hs : (2+log (2+(Fintype.card Bool:ℝ)) + log (2*D) + 1/(2*a-a))^L ≤ log K := by
    rw [Fintype.card_bool,Nat.cast_ofNat,show 2*a-a = a by ring]
    exact h.margin
  obtain ⟨ν,hν,_,hm,_⟩ := g (V := U) h.room.two h.one h.room.pos (by linarith [h.room.pos])
    h.a_small hs hc μ w hw
  exact ⟨ν,hν,hm false true⟩

include h in
lemma response (g : Regularization L) (hu : Bdd μ u 1) (hv : Bdd μ v 1)
    (hg : ∀ x, 0 < μ x → 8 ≤ vnorm (block F (u x) (v x))) :
    ∃ z, vnorm z ≤ 1 ∧ exp (-(K^(3*a))) <
      μ.prob (fun x => 5 < vnorm (combine F z *ᵥ u x)) := by
  obtain ⟨ν,hν,hm⟩ := h.pair g hu hv
  obtain ⟨n,hn,hc,hn'⟩ := order_choice h.room h.one h.dim
  have hi : (Fintype.card I : ℝ) + Fintype.card J ≤ 4^n :=
    (add_le_add h.ran h.dom).trans (by rwa [← two_mul])
  have hr : 0 < R := by linarith [h.size]
  have ht : 0 < T := by linarith [h.lower]
  have hu' : Bdd ν u 1 := fun x hx => hu x (hν.ac x hx)
  have hv' : Bdd ν v 1 := fun x hx => hv x (hν.ac x hx)
  refine direction_hit hν hr h.bounded (cost_small h.room hr h.log_le) hu' hv'
    (fun x hx => hg x (hν.ac x hx)) ?_
  exact (block_variance h.room.two h.room.pos (log_margin h.room) hv' hu' hm (by positivity)
    h.left h.right hn hi).trans (variance_small h.room hr h.log_le h.lower h.upper hn')

end Setting

end LogRank.ScaleSlice
