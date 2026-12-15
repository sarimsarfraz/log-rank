module
public import LogRank.ScaleModel.Stage

/-! One centered output group, with a final low input and a projected high input. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker

open ScaleTransfer ScaleTransfer.Coord
open scoped ComplexOrder ComplexConjugate


open ScaleCuts
variable {X V U H Z G I : Type} [Fintype X] [Fintype V] [Fintype U] [Fintype H] [Fintype Z]
  [Fintype G] [Fintype I] {p q : ℕ} {μ : Law X} {P S B M e : ℝ}
  {A : Coeff p U (H × G) Z} {L : Matrix V (RealSpace Z) ℝ}
  {s : X → Word U p × G → ℂ} {h : X → H → ℂ} {y : X → I → ℝ} {D : Matrix H I ℂ}

lemma AcceptedGroup.cap {z : Word U p × G → ℂ} (hs : AcceptedGroup A P S B z) :
    COp (cslice (grouped (canonical A)) z) P := by
  obtain ⟨u,g,ha,hg,rfl⟩ := hs.decomp
  refine ⟨ha.bound.nn,fun w => ?_⟩
  rw [grouped_applyC]
  apply (ha.bound.apply _).trans
  rw [cnorm_pair]
  exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (cnorm_nn _) hg) ha.bound.nn

lemma centered_response_bdd {F : Matrix Z (U × H) ℝ} {u : X → U → ℂ}
    (hs : ∀ x, 0 < μ x → COp (cslice F (u x)) B)
    (hb : 0 ≤ B) (hl : Op L M) (hh : CBdd μ h 1) :
    Bdd μ (fun x => response F L (u x - cmean μ u) (h x)) (M*(B+B)) := by
  intro x hx
  apply hl.eval
  rw [encode_norm,cslice_sub]
  simpa only [mul_one] using
    ((hs x hx).sub (cslice_mean_op hb hs)).eval (hh x hx)

lemma group_expr (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hD : COp D 2)
    (hp : 0 ≤ P) (hS : 1 ≤ S) (hy : Bdd μ y 1) :
    Expressed μ (p+p)
      (fun x => response (grouped (canonical A)) L (s x) (D *ᵥ lift (y x)))
      (p*(2*Fintype.card U)+1) (Fintype.card I * (2*Fintype.card G))
      (M*(realFactor p*P*4)) (slotFactor p*S) := by
  choose u g hu using fun x hx => (hs x hx).decomp
  let v := fun x => if hx : 0 < μ x then u x hx else 0
  let a := fun x => if hx : 0 < μ x then g x hx else 0
  let z := fun x => prodVec (y x) (encode (a x))
  have hD' : COp (D ⊗ₖ decode G) 4 := by
    simpa only [show (2:ℝ)*2 = 4 by norm_num] using hD.kron (decode_op G)
  have hz : Bdd μ z 1 := by
    intro x hx
    simp only [z,a,dite_eq_left hx,vnorm_prod,encode_norm]
    exact (mul_le_of_le_one_right (vnorm_nn _) (hu x hx).2.1).trans (hy x hx)
  have hv (x : X) (hx : 0 < μ x) : Accepted A P S (v x) := by
    simpa only [v,dite_eq_left hx] using (hu x hx).1
  have he := (Accepted.expressed hv ha hD' hp hS hz).output hl
  have hcard : (Fintype.card (I × RealSpace G) : ℝ) =
      Fintype.card I * (2*(Fintype.card G:ℝ)) := by simp [RealSpace,two_mul]
  rw [hcard] at he
  refine he.congr fun x hx => ?_
  simp only [response,v,z,a,dite_eq_left hx,(hu x hx).2.2,grouped_applyC,
    lift_pair,kron_pair,decode_encode]

def groupCap (p q : ℕ) (M P : ℝ) := 2*(padFactor q * (M*(realFactor p*P*4)))

theorem group_expr_center (hs : ∀ x, 0 < μ x → AcceptedGroup A P S B (s x))
    (ha : Op (canonical A) (P*S^p)) (hl : Op L M) (hD : COp D 2)
    (hp : 0 ≤ P) (hS : 1 ≤ S) (hy : Bdd μ y 1) (hq : p+p ≤ q)
    (he : (Fintype.card I:ℝ) ≤ e) (he' : Fintype.card I * (2*(Fintype.card G:ℝ)) ≤ e) :
    Expressed μ q
      (fun x => response (grouped (canonical A)) L (s x - cmean μ s) (D *ᵥ lift (y x)))
      (responseWidth p (Fintype.card U)) (2*e) (groupCap p q M P) (responseSlope p S) := by
  have hd : 1 ≤ p*(2*(Fintype.card U:ℝ))+1 := le_add_of_nonneg_left (by positivity)
  have hs' := one_le_mul_of_one_le_of_one_le
    ((by norm_num : (1:ℝ) ≤ 2).trans (slotFactor_ge p)) hS
  have hm := cslice_mean_op hp (fun x hx => (hs x hx).cap)
  have hu := (group_expr hs ha hl hD hp hS hy).mono le_rfl he' le_rfl
    (zero_le_one.trans hs') le_rfl
  have hv := expressed_mean_response hm hl hD hy hd (slotFactor p*S)
  have hM := hl.nn
  have hr := realFactor_ge p
  have hP : M*(P*2) ≤ M*(realFactor p*P*4) := by
    apply mul_le_mul_of_nonneg_left _ hM
    exact mul_le_mul (le_mul_of_one_le_left hp hr) (by norm_num) (by norm_num) (by positivity)
  have ht := (hv.mono le_rfl he hP (zero_le_one.trans hs') le_rfl).pad hs'
    (Nat.zero_le q)
  have hr' := padFactor_one q
  have he₀ := (Nat.cast_nonneg _).trans he
  apply ((hu.pad hs' hq).sub ht (by positivity) he₀ (by positivity) (by positivity)).congr
  intro x _
  exact response_left _ _ _ _ _

end LogRank.ScaleModel
