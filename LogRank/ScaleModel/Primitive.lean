module
public import LogRank.ScaleModel.RemoveTop

/-! Two independent samples supply the low and high variables of a primitive output. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleAffine ScaleTransfer ScaleCuts
variable {X Z U I J : Type} [Fintype X] [Fintype Z] [Fintype U]
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  {μ ν : Law X} {b : ReplaceData} {T : Tape X Z b.p} {C : Chart X Z b.p}
  {D : Scenario T C} {G R τ δ κ ε : ℝ}

abbrev TwinField (X Z : Type) := X → X → Z → ℝ

namespace Scenario

structure Realizes (D : Scenario T C) (μ : Law X) (G : ℝ) (f : TwinField X Z)
    (A : Channel Z b.p) (u : X → A.U → ℝ) (g : X → A.J → ℝ) (w : X → A.H → ℝ) : Prop where
  fits : b.Fits A
  uBound : Bdd μ u 1
  gBound : Bdd μ g 1
  wBound : Bdd μ w 1
  caps : ∀ x, 0 < μ x → Caps A.coeff (u x) b.P b.S
  op : ∀ x, 0 < μ x → Op (slice A.matrix (prodVec (power b.p (u x)) (g x))) b.B₁
  low : D.Reads μ G u
  last : D.Reads μ G g
  high : D.Reads μ G w
  eq : ∀ x, 0 < μ x → ∀ y, 0 < μ y →
    slice A.matrix (prodVec (power b.p (u x)) (g x)) *ᵥ w y = f x y

def Primitive (D : Scenario T C) (μ : Law X) (G : ℝ) (f : TwinField X Z) : Prop :=
  ∃ A u g w, D.Realizes μ G f A u g w

variable {H V : Type} [Fintype H] [Fintype V] {f : TwinField X Z}
  {A : Chart X Z b.p} {g : X → V → ℝ} {w : X → H → ℝ}

abbrev wrap (A : Chart X Z b.p) (B : Matrix A.H (H × V) ℝ) : Channel Z b.p :=
  ⟨A.U,H,V,A.fu,inferInstance,inferInstance,A.A * ((1 : Mat (Word A.U b.p)) ⊗ₖ B)⟩

omit [Fintype X] [Fintype Z] in
lemma wrap_apply (A : Chart X Z b.p) (B : Matrix A.H (H × V) ℝ)
    (x : X) (v : H → ℝ) (z : V → ℝ) :
    slice (wrap A B).matrix (prodVec (power b.p (A.u x)) z) *ᵥ v =
      A.map x *ᵥ B *ᵥ prodVec v z := by
  rw [Channel.matrix,grouped_apply,← atPower,canonical_power]
  change atPower (A.A * ((1 : Mat (Word A.U b.p)) ⊗ₖ B)) (A.u x) *ᵥ prodVec v z = _
  rw [atPower_input,← mulVec_mulVec]
  rfl

lemma primitive_of (q : b.Checks G R τ δ κ ε)
    {B : Matrix A.H (H × V) ℝ} (hB : Op B 1)
    (hu : (Fintype.card A.U:ℝ) ≤ b.d)
    (hh : (Fintype.card H:ℝ) ≤ b.h) (hv : (Fintype.card V:ℝ) ≤ b.e)
    (hs : LastSize H V b.t (4*max b.e b.t))
    (hu' : Bdd μ A.u 1) (hg : Bdd μ g 1) (hw : Bdd μ w 1)
    (hc : ∀ x, 0 < μ x → Caps A.A (A.u x) b.P b.S)
    (hop : ∀ x, 0 < μ x → ∀ v, vnorm (A.map x *ᵥ B *ᵥ prodVec v (g x)) ≤ b.B₁ * vnorm v)
    (hr : D.Reads μ G A.u) (hr' : D.Reads μ G g) (hr'' : D.Reads μ G w)
    (he : ∀ x, 0 < μ x → ∀ y, 0 < μ y → A.map x *ᵥ B *ᵥ prodVec (w y) (g x) = f x y) :
    D.Primitive μ G f := by
  have ht (x : X) (hx : 0 < μ x) : Caps (wrap A B).coeff (A.u x) b.P b.S := by
    simpa only [mul_one] using (hc x hx).input hB
  obtain ⟨x,hx⟩ := μ.exists_pos
  refine ⟨wrap A B,A.u,g,w,⟨hu,hh,hv,hs,(ht x hx).raw⟩,hu',hg,hw,ht,?_,hr,hr',hr'',?_⟩
  · exact fun x hx => ⟨q.B1X.nn,fun v => by rw [wrap_apply]; exact hop x hx v⟩
  · intro x hx y hy
    rw [wrap_apply]
    exact he x hx y hy

end Scenario
end LogRank.ScaleModel
