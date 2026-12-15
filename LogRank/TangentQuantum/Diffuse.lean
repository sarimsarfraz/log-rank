module
public import LogRank.TangentQuantum.Register

/-! Compression by testing the range of a coherent operator. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentQuantum
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K e D τ : ℝ} {m : ℕ} {s : Signal μ S} {f : X → E → ℝ}
  {A : Matrix (U × Y × S) E ℝ}

structure Program (U Y : Type) [Fintype U] [Fintype Y] (s : Signal μ S)
    (f : X → E → ℝ) (K e D : ℝ) (m : ℕ) : Prop where
  mark : 0 < Fintype.card U
  base : 2 ≤ K
  rate : 0 < e
  large : 25000/e ≤ log K
  exponent : 1 ≤ D
  power : 2 ≤ K^(e/4)
  copies : 1 ≤ m
  scale : TangentStates.exponent D ≤ log (K^(e/4))
  data : (Fintype.card (Option (U × Y)) : ℝ) ≤ (K^(e/4))^D
  aux : (Fintype.card S : ℝ) ≤ (K^(e/4))^(D*m)
  bounded : Bdd μ f 1
  scalar : Scalar μ K e (fun x => prodVec (f x) (s.v x))
  mixed : Mixed μ K e f s.v

def observe (A : Matrix (U × Y × S) E ℝ) (s : Signal μ S) (f : X → E → ℝ) :=
  coherent (regroup A) s.v f

lemma Program.bdd (p : Program U Y s f K e D m) {L : ℝ} (ha : Op A L) :
    Bdd μ (observe A s f) L := coherent_bdd p.bounded (regroup_op ha)

lemma Program.input [DecidableEq U] [DecidableEq Y] (p : Program U Y s f K e D m)
    (ha : Op A 1) {C : Mat (U × Y)} (hc : Op C 1)
    (hb : Bdd μ (fun x => C *ᵥ observe A s f x) 1) :
    TangentStates.Input (complete hb) s D (K^(e/4)) m := by
  refine ⟨p.exponent,p.power,p.copies,p.scale,p.data,p.aux,
    complete_cap p.base p.rate p.large hb ?_ ?_⟩
  · exact hc.scalar (coherent_scalar p.scalar (regroup_op ha))
  · intro y hy
    have h := coherent_first p.mixed (regroup_op ha) (Cᵀ *ᵥ y)
      (by simpa only [mul_one] using hc.transpose.eval hy)
    simpa only [mv_dot Cᵀ,transpose_transpose,dotProduct_comm _ y, observe] using h

lemma Program.energy [DecidableEq U] [DecidableEq Y] [DecidableEq S]
    (p : Program U Y s f K e D m)
    (ha : Op A 1) (ht : Op (√(Fintype.card U : ℝ) • tilt A) 1)
    {C : Mat (U × Y)} (hc : Contractive C)
    {Q : Mat Y} (hq : Q.PosSemidef) {a : ℝ} (h0 : 0 ≤ a)
    (hd : Dom (C * second μ (observe A s f) * Cᵀ) (a • ((1 : Mat U) ⊗ₖ Q)))
    {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1)
    (hp : a * (Q.trace / Fintype.card U) ≤ 1 / price m D δ) :
    rms μ (fun x => C *ᵥ observe A s f x) ^ 2 ≤ √(4 * δ) := by
  let M := regroup A
  let z x := C *ᵥ observe A s f x
  let r x := Mᵀ *ᵥ prodVec (z x) (s.v x)
  have hb : Bdd μ z 1 :=
    fun x hx => by simpa only [one_mul] using (op_effect hc).eval (p.bdd ha x hx)
  have hi := p.input ha (op_effect hc) hb
  have h₁ : (M * Mᵀ * (second μ z ⊗ₖ second μ s.v)).trace ≤ 1 / price m D δ := by
    refine (trace_tilt ht s hq p.mark h0 (second_psd μ z) ?_).trans hp
    exact (second_map μ (observe A s f) C).symm ▸ hd
  have h₂ : Contractive (M * Mᵀ) := by
    have h := (regroup_op ha).transpose.small
    have h' : Contractive (Mᵀᵀ * Mᵀ) := of_dom_one (gram_psd _) (by
      intro v
      rw [quad_gram,quad_one]
      exact h v)
    rwa [transpose_transpose] at h'
  have h₃ := nonunit_rare s hb hi hδ hδ' h₂ h₁
  have h₄ : rms μ r ≤ √(4 * δ) := by
    apply Real.sqrt_le_sqrt
    simpa only [r, vnorm_sq, ← quad_gram, transpose_transpose] using h₃
  have h₅ := (le_abs_self _).trans (rms_cs μ r f)
  have h₆ := (mul_le_of_le_one_right (rms_nn μ r) (rms_le zero_le_one p.bounded)).trans h₄
  rw [rms_dot]
  refine le_trans ?_ (h₅.trans h₆)
  refine μ.E_mono fun x _ => ?_
  have hg : z x ⬝ᵥ z x ≤ z x ⬝ᵥ observe A s f x := by
    have h := effect_sq hc (observe A s f x)
    rw [quad_gram, PowersEntropy.quad,dotProduct_comm (observe A s f x)] at h
    exact h
  refine hg.trans_eq ?_
  unfold r
  change z x ⬝ᵥ contract (s.v x) (M *ᵥ f x) = _
  rw [← mv_dot M, contract_dot]

end LogRank.TangentQuantum
