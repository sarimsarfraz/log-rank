module

public import LogRank.ScaleTransfer.LocalMaps

/-! Perpendicular projections and the two local sets of dual tests. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


variable {H I J : Type} [Fintype H] [Fintype J]
  {W : J → Type} [∀ j, Fintype (W j)] {b : ℕ}
  {N : Gauge (∀ i, W i)} {A : I → Matrix (∀ i, W i) H ℝ}
  {Y : Gauge H} {F M R : ℝ} {p : H → ℝ} {x : H → ℂ} {S : Set (H → ℂ)}

def secondAtoms (Y : Gauge H) : Set (H → ℂ) :=
  (fun d => (1/4096:ℂ) • d) '' atoms Y

omit [Fintype H] in
lemma second_phases (Y : Gauge H) : HasPhases (secondAtoms Y) := by
  rintro _ ⟨d,hd,rfl⟩ a ha
  obtain ⟨j,u,hu,rfl⟩ := Set.mem_iUnion.mp hd
  have hh : cnorm (a • u) ≤ 1 := by rw [cnorm_smul,ha,one_mul]; exact hu
  exact ⟨_,mem_atoms Y j hh,by simp only [adj,mulVec_smul,smul_comm (1/4096:ℂ)]⟩

lemma second_bound (Y : Gauge H) (hR : 1 ≤ R) (hm : R ≤ M)
    (hY : ∀ j, Bound (Y.B j) R) (b : ℕ) :
    LocalBound (observations Y b) (secondAtoms Y) M := by
  rintro _ ⟨d,hd,rfl⟩
  constructor
  · rw [cnorm_smul]
    exact (mul_le_of_le_one_left (cnorm_nn _) (by norm_num)).trans
      ((atom_bound hY (zero_le_one.trans hR) d hd).trans hm)
  obtain ⟨j,u,hu,he⟩ := repeated_atom Y b hd
  refine ⟨(1/4096)^b,⟨j,(1/4096:ℂ)^b • u,?_,?_⟩,?_⟩
  · rw [cnorm_smul,norm_pow]
    norm_num
    exact hu
  · intro v
    rw [dotProduct_smul,smul_eq_mul,he,dotProduct_smul,smul_eq_mul,mul_pow]
  rw [← mul_pow]
  exact pow_le_one₀ (by norm_num) (by norm_num)

lemma second_small (Y : Gauge H) {x : H → ℝ} (hx : Y.adm x) (b : ℕ) :
    ∀ i : (observations Y b).J,
      cnorm (opC ((observations Y b).B i) (pw b (lift x))) ≤ 1 := by
  have ht : ∀ j : Y.J, cnorm (opC (powM b (Y.B j)) (pw b (lift x))) ≤ 1 := by
    intro j
    rw [opC_powM,opC_lift,cnorm_pw,cnorm_lift]
    exact pow_le_one₀ (vnorm_nn _) (hx.2 j)
  exact ht

def perp (p : H → ℝ) (x : H → ℂ) := x - (x ⬝ᵥ lift p) • lift p

lemma perp_dot (hp : vnorm p = 1) (x : H → ℂ) : perp p x ⬝ᵥ lift p = 0 := by
  rw [perp,sub_dotProduct,smul_dotProduct,smul_eq_mul,dot_lift,← vnorm_sq,hp,
    one_pow,Complex.ofReal_one,mul_one,sub_self]

lemma UnitTests.base (h : UnitTests (localSet p F S) x) : cnorm x ≤ 1 :=
  h.norm (local_unit _ _ _)

lemma UnitTests.perp_bound (h : UnitTests (localSet p F S) x)
    (hp : vnorm p = 1) (hf : 0 < F) : cnorm (perp p x) ≤ 1/F := by
  let u := unitDual (perp p x)
  have ho : u ⬝ᵥ lift p = 0 := by
    rw [show u = unitDual (perp p x) from rfl,unitDual,smul_dotProduct,
      star_dotProduct,star_lift,dotProduct_comm,perp_dot hp,star_zero,smul_zero]
  have he : x ⬝ᵥ u = (cnorm (perp p x) : ℂ) := by
    have ht : perp p x ⬝ᵥ u = _ := dual_pair (perp p x)
    rw [perp,sub_dotProduct,smul_dotProduct,dotProduct_comm (lift p),ho,smul_zero,sub_zero] at ht
    exact ht
  have hd : (F:ℂ) • u ∈ localSet p F S := by
    refine Or.inr (Or.inl ⟨by rw [smul_dotProduct,ho,smul_zero],?_⟩)
    rw [cnorm_real_smul,abs_of_pos hf]
    exact mul_le_of_le_one_right hf.le (dual_le _)
  have hh := h _ hd
  rw [dotProduct_smul,smul_eq_mul,he,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos hf,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (cnorm_nn _)] at hh
  rwa [le_div_iff₀ hf,mul_comm]

lemma UnitTests.first (h : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hf : 0 < F) (i : I) : Tests N (opC (A i) x) (4096/F) := by
  intro w hw
  have hd : ((F/4096:ℝ):ℂ) • adj (A i) (product w) ∈ localSet p F (firstAtoms N A F) :=
    Or.inr (Or.inr ⟨i,w,1,hw,norm_one,by rw [one_mul]⟩)
  have hh := h _ hd
  rw [dotProduct_smul,smul_eq_mul,dot_adj,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (by positivity)] at hh
  rw [dotProduct_comm,le_div_iff₀ hf,opC]
  linarith only [hh]

lemma UnitTests.projected (h : UnitTests (localSet p F (firstAtoms N A F)) x)
    (hp : vnorm p = 1) (hf : 0 < F) (ht : firstTests N A p (1/F)) (i : I) :
    Tests N (opC (A i) (perp p x)) (4097/F) := by
  have hh := cs x (lift p)
  rw [cnorm_lift,hp,mul_one] at hh
  rw [perp,opC_sub,opC_smul,opC_lift]
  refine ((h.first hf i).sub ((ht i).scale _)).mono ?_
  have hm := mul_le_of_le_one_left (by positivity : 0 ≤ 1/F) (hh.trans h.base)
  linarith only [hm,show 4097/F = 4096/F + 1/F by ring]

lemma UnitTests.second (h : UnitTests (localSet p F (secondAtoms Y)) x)
    (j : Y.J) : cnorm (opC (Y.B j) x) ≤ 4096 := by
  apply atom_eval (N := Y)
  intro d hd
  have hu := h ((1/4096:ℂ) • d) (Or.inr (Or.inr ⟨d,hd,rfl⟩))
  rw [dotProduct_smul,smul_eq_mul,norm_mul] at hu
  norm_num at hu
  linarith only [hu,Complex.re_le_norm (x ⬝ᵥ d)]

end LogRank.ScaleTransfer.Coord
