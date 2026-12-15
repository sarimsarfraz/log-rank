module
public import LogRank.ScaleModel.Correct

/-! Normalizing one coefficient, fitting its correction, and retaining the bounded residual. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts

def value (A : Coeff p U H Z) [Fintype U] [Fintype H]
    (u : X → U → ℝ) (h : X → H → ℝ) (x : X) :=
  atPower A (u x) *ᵥ h x

/-- A pointwise correction is valid on all of the new support. -/
def Corrects (p q : ℕ) (d e z P S B d' e' P' S' ε c : ℝ) : Prop :=
  ∀ {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
    {μ : Law X} {u : X → U → ℝ} {h : X → H → ℝ} {A : Coeff p U H Z} {b : ℝ},
    (Fintype.card U:ℝ) ≤ d → (Fintype.card H:ℝ) ≤ e → (Fintype.card Z:ℝ) ≤ z →
    Bdd μ u 1 → Bdd μ h 1 → (∀ x, 0 < μ x → Caps A (u x) P S) →
    Bdd μ (value A u h) b →
      ∃ (ν : Law X) (F : Coeff p U H Z) (v y : X → H → ℝ), Shift μ ν c ∧
        Op F (P*S^p) ∧
        (∀ x, 0 < ν x → Caps F (u x) P S ∧ Op (atPower F (u x)) B) ∧
        Bdd ν v (B*b+1) ∧ Expressed ν q y d' e' P' S' ∧
        Bdd ν (value A u h - (value F u v + value F u y)) ε

variable {s : Stage} {a : Allowance} {p q : ℕ} {d e z P S B t R θ δ ε Λ N : ℝ}

theorem WeakPlan.corrects (r : WeakPlan s a p d e z P S B t R θ δ)
    (hr : WeakPlan.FitReady s a θ δ ε Λ N)
    (hB : 2*multiplier s.C s.D (10*base) ≤ B)
    (hsize : s.RegSize (10*base) (11*base) 1) :
    Corrects p a.q d e z P S B (N*a.d) (N*a.e) (Λ*a.P) (a.S*N) (B*(2*√ε))
      (s.K^(11*base)+(log 2+s.K^(5*base))) := by
  intro X U H Z _ _ _ _ μ u h A b hd he hz hu hh ha hf
  have hU := (word_card_le r.hd hd (le_rfl : p ≤ p)).trans r.dimU
  obtain ⟨ρ,hρ,hreg,_⟩ := refresh_one s.reg hsize le_rfl hU (hu.power p)
  let G := canonical A
  let M := Normalization.make ρ (fun x => atPower G (u x))
  have hA : Op G (P*S^p) := by
    obtain ⟨x,hx⟩ := μ.exists_pos
    exact (ha x hx).raw
  obtain ⟨ν,y,hν,hL,hy,herr⟩ :=
    r.normalized (M := M) hr hd he hz (hu.shift hρ) (hh.shift hρ)
      (fun x hx => (ha x (hρ.support hx)).canonical) hA hreg hB
  have hc := hρ.trans hν
  let F := G * ((1 : Mat (Word U p)) ⊗ₖ M.E)
  have hF : Op F (P*S^p) := hA.on_right (by
    simpa only [one_mul] using (Op.one (Word U p)).kron M.contract)
  have hFL (x : X) : atPower F (u x) = M.L x := atPower_input _ _ _
  have hp (x : X) : atPower G (u x) = atPower A (u x) := canonical_power A _
  have hfg : Bdd ν (fun x => atPower G (u x) *ᵥ h x) b :=
    fun x hx => by simpa only [hp,value] using hf x (hc.support hx)
  refine ⟨ν,F,M.active h,y,hc,hF,?_,M.active_bound (hh.shift hc) hfg hL,hy,?_⟩
  · intro x hx
    have ht := (ha x (hc.support hx)).canonical.input M.contract
    rw [mul_one] at ht
    exact ⟨ht,(hFL x).symm ▸ hL x hx⟩
  intro x hx
  rw [Pi.sub_apply,Pi.add_apply,value,value,value,← hp,hFL,M.exact_split,Matrix.mulVec_add,
    add_sub_add_left_eq_sub,← Matrix.mulVec_sub]
  exact (hL x hx).eval (herr x hx)

lemma Corrects.mono {d' e' P' S' d'' e'' P'' S'' c c' ε' : ℝ}
    (h : Corrects p q d e z P S B d' e' P' S' ε c)
    (hd : d' ≤ d'') (he : e' ≤ e'') (hp : P' ≤ P'') (hs : 0 ≤ S') (hs' : S' ≤ S'')
    (hε : ε ≤ ε') (hc : c ≤ c') :
    Corrects p q d e z P S B d'' e'' P'' S'' ε' c' := by
  intro X U H Z _ _ _ _ μ u g A b hu hh hz hv hg ha hf
  obtain ⟨ν,F,v,y,hν,hF,hL,hv',hy,herr⟩ := h hu hh hz hv hg ha hf
  exact ⟨ν,F,v,y,hν.mono hc,hF,hL,hv',hy.mono hd he hp hs hs',herr.mono hε⟩

#print axioms WeakPlan.corrects

end LogRank.ScaleModel
