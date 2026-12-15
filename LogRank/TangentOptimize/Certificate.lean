module
public import LogRank.TangentOptimize.Evaluate

/-! The identity test, changes of support and fixed linear maps. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentOptimize
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel
open scoped Classical Matrix Kronecker ComplexOrder

open CubePower TangentQuantum

variable {X P U V Y Z E S : Type} [Fintype X] [Fintype P] [Fintype U] [Fintype V]
  [Fintype Y] [Fintype Z] [Fintype E] [Fintype S] {μ : Law X}


variable {K M M' L δ δ' : ℝ} {ν : Law X} {z : X → U × Z → ℝ}

lemma seed_norm (X U : Type) [Fintype U] (hu : 0 < Fintype.card U) (x : X) :
    vnorm (seed X U x) = 1 := by
  have hp : 0 < (Fintype.card U:ℝ) := Nat.cast_pos.mpr hu
  rw [vnorm]
  simp only [seed,dotProduct,Fintype.sum_prod_type,ite_mul,zero_mul,mul_ite,mul_zero,
    ite_true,Finset.sum_ite_eq,mem_univ,sum_const,card_univ,nsmul_eq_mul]
  rw [← sq,inv_pow,Real.sq_sqrt hp.le,mul_inv_cancel₀ hp.ne',Real.sqrt_one]

omit [Fintype X] [Fintype U] in
lemma move_id (z : X → U × Z → ℝ) :
    move (fun _ => (1 : Mat Z)) z = z := by
  ext x i
  change ((1 : Mat Z) *ᵥ (fun v => z x (i.1,v))) i.2 = _
  rw [one_mulVec]

def unitSignal (μ : Law X) : Signal μ Unit :=
  ⟨fun _ _ => 1, fun _ _ => by simp [dotProduct]⟩

lemma Certificate.start (X U : Type) [Fintype X] [Fintype U] (μ : Law X)
    {K : ℝ} (hk : 2 ≤ K) (hu : 0 < Fintype.card U) : Certificate μ (seed X U) K 2 := by
  refine ⟨hk,le_rfl,fun x _ => (seed_norm X U hu x).le.trans (by norm_num),fun δ hd _ => ?_⟩
  let s := unitSignal μ
  refine ⟨Unit,_,s,(1 : Mat U) ⊗ₖ (1 : Mat Unit),?_,?_,?_⟩
  · rw [Fintype.card_unit,Nat.cast_one]
    exact Real.one_le_rpow (by linarith) (by positivity)
  · exact ((Op.one U).kron (Op.one Unit)).mono (by norm_num)
  · intro x hx
    rw [rotation_eval]
    simp only [move,evaluate_const _ (s.unit _ hx)]
    change vnorm (seed X U x - move (fun _ => (1 : Mat U)) (seed X U) x) ≤ δ
    rw [move_id,sub_self,vnorm_zero]
    exact hd.le

lemma Certificate.restrict (h : Certificate μ z K M) (hν : ν.AC μ) : Certificate ν z K M := by
  refine ⟨h.1,h.2.1,fun x hx => h.2.2.1 x (hν x hx),fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 δ hd hd'
  exact ⟨S,i,⟨s.v,fun x hx => s.unit x (hν x hx)⟩,A,hc,ha,fun x hx => hb x (hν x hx)⟩

lemma Certificate.mono (h : Certificate μ z K M) (hM : M ≤ M') : Certificate μ z K M' := by
  refine ⟨h.1,h.2.1.trans hM,h.2.2.1.mono hM,fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,A,hc,ha,hb⟩ := h.2.2.2 δ hd hd'
  exact ⟨S,i,s,A,hc.trans (Real.rpow_le_rpow_of_exponent_le (by linarith [h.1])
    (div_le_div_of_nonneg_right hM hd.le)),ha.mono hM,hb⟩

lemma Certificate.fixed {A : Matrix Y Z ℝ} (h : Certificate μ z K M)
    (hl : 1 ≤ L) (ha : Op A L) : Certificate μ (liftField A z) K (L*M) := by
  have hm := h.2.1
  have hp : 0 < L := zero_lt_one.trans_le hl
  refine ⟨h.1,hm.trans (le_mul_of_one_le_left (by linarith) hl),lift_bdd ha h.2.2.1,
    fun δ hd hd' => ?_⟩
  obtain ⟨S,i,s,B,hc,hb,he⟩ := h.2.2.2 (δ/L) (by positivity)
    (div_le_one_of_le₀ (hd'.trans hl) hp.le)
  have hc' : M/(δ/L) = L*M/δ := by field_simp
  rw [hc'] at hc
  have ho := (ha.kron (Op.one S)).comp hb
  rw [mul_one] at ho
  refine ⟨S,i,s,_,hc,ho,?_⟩
  have hh := lift_bdd ha he
  rw [lift_sub,rotation_eval,lift_move,mul_div_cancel₀ _ hp.ne'] at hh
  simp only [rotation_eval,evaluate_left]
  exact hh

lemma Almost.restrict (h : Almost μ z M δ) (hν : ν.AC μ) : Almost ν z M δ := by
  obtain ⟨A,ha,hb⟩ := h
  exact ⟨A,ha,fun x hx => hb x (hν x hx)⟩

lemma Almost.mono (h : Almost μ z M δ) (hM : M ≤ M') (hd : δ ≤ δ') :
    Almost μ z M' δ' := by
  obtain ⟨A,ha,hb⟩ := h
  exact ⟨A,ha.mono hM,hb.mono hd⟩

end LogRank.TangentOptimize
