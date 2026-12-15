module
public import LogRank.TangentCoarse.Witness

/-!
# Termination of the pointwise residual iteration
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize TangentArity
variable {t : Tools} {p : Plan t} {m i : ℕ} {a : ℝ}
  {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
  {μ ν ρ : Law X} {u : Signal μ U} {v : Signal ν V}

namespace Plan

def toll (p : Plan t) (a : ℝ) := 8*p.K^(a-3*p.σ)

def mismatch (p : Plan t) := tiny p.K p.σ + 2*√(8*p.s)

/-- The terminal mark retains its source law for later comparison of entropy. -/
def Terminal (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (V : Type) (_ : Fintype V) (v : Signal ν V) (A : Matrix V U ℝ),
    Shift μ ν (p.K^(a-2*p.σ)/2) ∧ Ready v p.K p.D p.σ a (p.Q m) ∧ LowGap v m ∧
    Op A 2 ∧ Bdd ν (v.v - fun x => A *ᵥ u.v x) p.mismatch

def Fitted (p : Plan t) (a : ℝ) (m : ℕ) (u : Signal μ U) : Prop :=
  ∃ (ν : Law X) (h : History X U p.J) (i : ℕ), Shift μ ν (p.K^(a-2*p.σ)/2) ∧
    p.Account m ν u.v h i ∧ ∀ x, 0 < ν x → 8*p.s ≤ vnorm (h.total x)^2

lemma Loop.toll_bound (q : p.Loop m) {i : ℕ} (hi : i ≤ p.rounds) (a : ℝ) :
    (i:ℝ)*p.toll a ≤ p.K^(a-2*p.σ)/2 := by
  have hi' : (i:ℝ) ≤ p.rounds := by exact_mod_cast hi
  have hc : 16*(i:ℝ)*tiny p.K p.σ ≤ 1 := by
    refine (mul_le_mul_of_nonneg_right ?_ q.slack.lpos.le).trans q.cost
    linarith only [hi',Nat.cast_nonneg (α := ℝ) i]
  have hh := q.slack.pay hc (by linarith : a-3*p.σ+p.σ ≤ a-2*p.σ)
  unfold toll
  linarith only [hh]

lemma Loop.mark_shift (q : p.Loop m) (ha : 0.09 ≤ a)
    (h : Shift μ ν ((i:ℝ)*p.toll a)) (hi : i+1 ≤ p.rounds) (hρ : Shift ν ρ 1) :
    Shift μ ρ (p.K^(a-2*p.σ)/2) := by
  apply h.step hρ
  refine le_trans ?_ (q.toll_bound hi a)
  rw [Nat.cast_add,Nat.cast_one,toll]
  linarith only [one_le_rpow p.k1 (by linarith only [q.slack.le,ha] : 0 ≤ a-3*p.σ)]

lemma Loop.attempt (q : p.Loop m) (ha : 0.09 ≤ a) (i : ℕ) :
    ((i:ℝ)*p.toll a + 1) + 4*p.K^(a-3*p.σ) + p.K^(3*rate) ≤
      ((i+1:ℕ):ℝ)*p.toll a := by
  rw [Nat.cast_add,Nat.cast_one,toll]
  linarith only [one_le_rpow p.k1 (by linarith only [q.slack.le,ha] : 0 ≤ a-3*p.σ),
    rpow_le_rpow_of_exponent_le p.k1
      (by unfold rate; linarith only [q.slack.le,ha] : 3*rate ≤ a-3*p.σ)]

lemma terminal_bound {A : Matrix V U ℝ} {w : ℝ} {r : X → U → ℝ}
    (hA : Op A 1) (hw : 1/2 ≤ w) (hr : Bdd ν (r-u.v) √(8*p.s))
    (he : Bdd ν (v.v - fun x => w⁻¹ • (A *ᵥ r x)) (tiny p.K p.σ)) :
    Op (w⁻¹ • A) 2 ∧ Bdd ν (v.v - fun x => (w⁻¹ • A) *ᵥ u.v x) p.mismatch := by
  have hp : 0 < w := by linarith
  have hb : Op (w⁻¹ • A) 2 := (hA.scale (inv_nonneg.mpr hp.le)).mono
    (by rw [mul_one,inv_le_iff_one_le_mul₀ hp]; linarith)
  refine ⟨hb,fun x hx => ?_⟩
  change vnorm (v.v x - (w⁻¹ • A) *ᵥ u.v x) ≤ _
  rw [← sub_add_sub_cancel (v.v x) ((w⁻¹ • A) *ᵥ r x)]
  refine (vnorm_add _ _).trans (add_le_add ?_ ?_)
  · rw [smul_mulVec]
    exact he x hx
  rw [← mulVec_sub]
  exact hb.eval (hr x hx)

set_option maxHeartbeats 800000 in
theorem Loop.finish (q : p.Loop m) (hu : Input u p.K p.D p.σ a)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) : p.Terminal a m u ∨ p.Fitted a m u := by
  by_contra! h
  have grow (i : ℕ) (hi : i ≤ p.rounds) :
      ∃ (ν : Law X) (b : History X U p.J), Shift μ ν ((i:ℝ)*p.toll a) ∧
        p.Account m ν u.v b i := by
    induction i with
    | zero =>
      exact ⟨μ,History.initial X U p.J,by simpa using Shift.refl μ,
        History.initial_valid (signal_bdd u)⟩
    | succ i ih =>
      obtain ⟨ρ,b,hρ,hb⟩ := ih (Nat.le_of_succ_le hi)
      obtain ⟨τ,hτ,ht⟩ := History.dichotomy (u := u.v) b ρ p.s
      have ht' := q.mark_shift ha hρ hi hτ
      rcases ht with ht|ht
      · exact (h.2 ⟨τ,b,i,ht',hb.shift hτ,ht⟩).elim
      obtain ⟨ν,V,hV,v,A,w,hν,hv,hd,hA,hw,_,he⟩ :=
        hu.mark q.slack t.reg p.hd ha ha' q.reg q.powers q.qsmall ht'
          (hb.residual.shift hτ) (ht.mono p.close)
      have hb' := (hb.shift hτ).shift hν
      by_cases hg : LowGap v m
      · obtain ⟨hA',he'⟩ := terminal_bound hA hw (ht.shift hν) he
        have hs := ((hρ.trans hτ).trans hν).mono
          (((le_add_of_nonneg_right (rpow_nonneg p.k0.le _)).trans (q.attempt ha i)).trans
            (q.toll_bound hi a))
        exact (h.1 ⟨ν,V,hV,v,_,hs,hv,hg,hA',he'⟩).elim
      obtain ⟨η,b',hη,hb''⟩ := q.witness ha hv hg hd hA hw he hb'
      exact ⟨η,b',((hρ.trans hτ).trans hν).step hη (q.attempt ha i),hb''⟩
  obtain ⟨_,_,_,hb⟩ := grow p.rounds le_rfl
  have hc := hb.count p.cap_pos
  rw [rounds,Nat.cast_add,Nat.cast_one] at hc
  linarith only [hc,Nat.le_ceil (p.cap^2)]

end Plan
end LogRank.TangentCoarse

