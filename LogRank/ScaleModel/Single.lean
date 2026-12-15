module
public import LogRank.ScaleModel.Extraction
public import LogRank.ScaleModel.Crossing
public import LogRank.ScaleModel.Postprocess

/-! Applying the abstract cut estimate with one repeated low group and one high partner. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X U H Z : Type} [Fintype X] [Fintype U] [Fintype H] [Fintype Z]
  {μ : Law X} {α K C D R W B M P S σ ξ τ : ℝ} {p L : ℕ}
  {A F : Coeff p U H Z} {z v h : X → H → ℝ} {u : X → U → ℝ}

/-- Positive when the independent term is larger. -/
def signedCut (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (v h : X → H → ℝ) : ℝ :=
  μ.E (fun x => v x ⬝ᵥ
    ((averagePair μ (fun y => atPower F (u y)) (fun y => atPower A (u y)) -
      (atPower F (u x))ᵀ * atPower A (u x)) *ᵥ h x))

lemma signedCut_eq (μ : Law X) (F A : Coeff p U H Z)
    (u : X → U → ℝ) (v h : X → H → ℝ) :
    ScaleCuts.discrepancy μ (crossing F (singleOutput (canonical A)))
      v (fun x => power p (u x)) (fun x (_ : Unit) => h x)
      (fun x (_ : Fin p) => u x) = -signedCut μ F A u v h := by
  rw [single_discrepancy]
  have he (x : X) : product (fun _ : Fin p => u x) = power p (u x) := rfl
  have ha (x : X) : slice (canonical A) (power p (u x)) = atPower A (u x) :=
    canonical_power A _
  have hf (x : X) : slice F (power p (u x)) = atPower F (u x) := rfl
  simp only [he,ha,hf,signedCut,sub_mulVec,← mulVec_mulVec,dotProduct_sub,
    Law.E_sub,neg_sub,averagePair_test,mv_dot (atPower F _)ᵀ,transpose_transpose]

lemma unfold_phase {G : Mat H} {R : ℝ} {Y : X → Z → ℂ}
    {A : Matrix H Z ℝ} (hG : Op G 1) (ha : Op A R) (μ : Law X) (z : X → H → ℝ) :
    ∃ B : Matrix H (RealSpace Z) ℝ, Op B R ∧
      ‖cE μ (fun x => lift (G *ᵥ z x) ⬝ᵥ opC A (Y x))‖ =
        μ.E (fun x => z x ⬝ᵥ (B *ᵥ encode (Y x))) := by
  obtain ⟨B,hb,he⟩ := real_phase ha.lift μ (fun x => G *ᵥ z x) Y
  refine ⟨Gᵀ * B,hG.transpose.on_left hb,?_⟩
  simpa only [opC,← mulVec_mulVec,mv_dot Gᵀ,transpose_transpose] using he

lemma single_cut (he : Extract α C L)
    (hb : CutBudget K D R ξ τ p 1 L)
    (hH : (Fintype.card H:ℝ) ≤ K^D)
    (hU : (Fintype.card (Word U p):ℝ) ≤ K^D)
    (hHU : (Fintype.card H:ℝ)*Fintype.card (Word U p) ≤ K^D)
    (hA : Op (canonical A) W) (hF : Op F W) (hR : W*W ≤ R)
    {N Q : Gauge (Word U p)} (hn : N.cost R (K^(10*gaugeRate α)))
    (hq : Q.cost R (K^(10*gaugeRate α)))
    (hn' : TestsPencil N F B M) (hq' : TestsSlots Q A P S M)
    (hu : Bdd μ u 1) (hh : Bdd μ h 1) (hz : Bdd μ z 1)
    {G : Mat H} (hG : Op G 1)
    (hf : ∀ x, 0 < μ x → Op (atPower F (u x)) B)
    (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hv : Scalar μ K base (fun x => G *ᵥ z x))
    (hu' : Scalar μ K base (fun x => power p (u x)))
    (hvh : Mixed μ K base (fun x => G *ᵥ z x) h)
    (hs : Spread μ (fun x => G *ᵥ z x) σ) (hs0 : 0 ≤ σ)
    (hs1 : σ * K^α ≤ 1) (hs2 : (Fintype.card H:ℝ) * σ ≤ (K^α)^2)
    (ht : τ ≤ signedCut μ F A u (fun x => G *ᵥ z x) h) :
    ∃ (ν : Law X) (T : Matrix H (RealSpace Z) ℝ) (s : X → Word U p → ℂ)
      (g : X → H → ℂ), Shift μ ν (K^(base/2)) ∧ Op T (M*B) ∧ CBdd ν s 1 ∧
      CBdd ν g 1 ∧ (∀ x, 0 < ν x → Accepted A (M*P) S (s x)) ∧ Stable ν K s ∧
      precision C D R ξ τ p 1 <
        ν.E (fun x => z x ⬝ᵥ response (canonical A) T (s x - cmean ν s) (g x)) := by
  let v := fun x => G *ᵥ z x
  let t := fun x (_ : Fin p) => u x
  let w := fun x (_ : Unit) => h x
  have hcost : CutBudget K D R ξ τ (Fintype.card (Fin p)) (Fintype.card Unit) L :=
    by simpa using hb
  have hdim : (Fintype.card ((Unit → H) × Word U p):ℝ) ≤ K^D :=
    by simpa [Fintype.card_fun] using hHU
  have hreg : Regular μ K α v (fun x => power p (u x)) w t :=
    single_regular (fun _ => rfl) hv hu' hvh hs hs0 hs1 hs2
  have hth : τ ≤ |ScaleCuts.discrepancy μ (crossing F (singleOutput (canonical A))) v
      (fun x => power p (u x)) w t| := by
    unfold w t
    rw [signedCut_eq,abs_neg]
    exact ht.trans (le_abs_self _)
  obtain ⟨ν,l,g,s,hc,hl,hsg,_,hst,hlow⟩ := extract_eq he hcost hH hU hdim μ
    (crossing F (singleOutput (canonical A))) N Q v (fun x => power p (u x)) w t
    ((hF.crossing hA.singleOutput).mono hR) hn hq
    (fun x hx => ⟨(hG.eval (hz x hx)).trans (by norm_num),
      hn'.actual _ (hu.power p x hx) (hf x hx),fun _ => hh x hx,fun _ => hu x hx,
      hq'.actual _ (hu x hx) (ha x hx)⟩) hreg hth
  rw [single_witness,Fintype.card_fin,Fintype.card_unit,Nat.cast_one] at hlow
  let r := fun x => product (s x)
  let Y := fun x => cslice (canonical A) (r x - cmean ν r) *ᵥ g x ()
  obtain ⟨T,hT,heq⟩ := unfold_phase (Y := Y) hG (hn'.real hl).transpose ν z
  refine ⟨ν,T,r,fun x => g x (),hc,hT,fun x hx => (hsg x hx).2.2.1,
    fun x hx => (hsg x hx).1 (),fun x hx => hq'.accepted _ (hsg x hx).2.2
      (ProductWord.cword _), hst, ?_⟩
  exact hlow.trans_eq heq

end LogRank.ScaleModel
