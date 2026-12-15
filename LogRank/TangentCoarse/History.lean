module
public import LogRank.TangentCoarse.Piece

/-!
# Greedy residual energy and grouping by the selected arity
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

open TangentOptimize
variable {X U V W : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
  {μ ν : Law X} {J i : ℕ} {u : X → U → ℝ} {M d e : Index J → ℝ} {R z c : ℝ}

/-- The columns of each piece are grouped by the inverse theorem's arity.
We count summands as reals to simplify charging the squared improvement. -/
structure History (X U : Type) (J : ℕ) where
  p : Index J → Piece X U
  k : Index J → ℝ

namespace History
variable {h : History X U J}

def total (h : History X U J) (x : X) : U → ℝ := ∑ j, (h.p j).value x

structure Valid (h : History X U J) (μ : Law X) (u : X → U → ℝ)
    (M d e : Index J → ℝ) (R z : ℝ) (i : ℕ) : Prop where
  groups : ∀ j, (h.p j).Valid μ u (h.k j) (d j) (e j) z
  energy : ∀ x, 0 < μ x → vnorm (u x - h.total x)^2 + (i:ℝ) * (R⁻¹)^2 ≤ 1
  charges : ∀ x, 0 < μ x → ∀ j, vnorm (u x - h.total x)^2 + h.k j * ((M j)⁻¹)^2 ≤ 1

lemma Valid.shift (a : h.Valid μ u M d e R z i) (b : Shift μ ν c) :
    h.Valid ν u M d e R z i :=
  ⟨fun j => (a.groups j).shift b,fun x hx => a.energy x (b.support hx),
    fun x hx => a.charges x (b.support hx)⟩

lemma Valid.residual (a : h.Valid μ u M d e R z i) : Bdd μ (u-h.total) 1 := by
  intro x hx
  apply le_of_sq_le_sq _ zero_le_one
  rw [Pi.sub_apply,one_pow]
  exact (le_add_of_nonneg_right (by positivity)).trans (a.energy x hx)

private lemma pay {s t w : ℝ} (hs : 0 < s) (h : w^2 + t*(s⁻¹)^2 ≤ 1) :
    t ≤ s^2 := by
  rw [inv_pow,← div_eq_mul_inv] at h
  exact (div_le_one (by positivity)).mp (by linarith only [h,sq_nonneg w])

lemma Valid.count (a : h.Valid μ u M d e R z i) (hR : 0 < R) : (i:ℝ) ≤ R^2 := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact pay hR (a.energy x hx)

lemma Valid.charged (a : h.Valid μ u M d e R z i) {j : Index J} (hj : 0 < M j) :
    h.k j ≤ M j^2 := by
  obtain ⟨x,hx⟩ := μ.exists_pos
  exact pay hj (a.charges x hx j)

def initial (X U : Type) (J : ℕ) : History X U J :=
  ⟨fun _ => Piece.blank X U,fun _ => 0⟩

lemma initial_valid (a : Bdd μ u 1) : (initial X U J).Valid μ u M d e R z 0 := by
  have hh (x : X) (hx : 0 < μ x) : vnorm (u x)^2 ≤ 1 :=
    pow_le_one₀ (vnorm_nn _) (a x hx)
  refine ⟨fun _ => Piece.blank_valid,fun x hx => ?_,fun x hx _ => ?_⟩ <;>
    simpa [total,initial,Piece.blank_value] using hh x hx

def extend (h : History X U J) (j : Index J) (p : Piece X U) : History X U J :=
  ⟨fun l => if j = l then (h.p l).merge p else h.p l,
   fun l => if j = l then h.k l + 1 else h.k l⟩

omit [Fintype X] [Fintype U] in
lemma extend_total (h : History X U J) (j : Index J) (p : Piece X U) (x : X) :
    (h.extend j p).total x = h.total x + p.value x := by
  have ht (l : Index J) :
      ((h.extend j p).p l).value x = (h.p l).value x + if j = l then p.value x else 0 := by
    by_cases he : j = l <;> simp [extend,he,Piece.merge_value]
  simp only [total,ht,sum_add_distrib,sum_ite_eq,mem_univ,ite_true]

lemma Valid.extend (a : h.Valid μ u M d e R z i) {j : Index J} {p : Piece X U}
    (b : p.Valid μ u 1 (d j) (e j) z) (hj : 0 < M j) (hl : M j ≤ R)
    (he : ∀ x, 0 < μ x →
      vnorm (u x - h.total x - p.value x)^2 + ((M j)⁻¹)^2 ≤ vnorm (u x - h.total x)^2) :
    (h.extend j p).Valid μ u M d e R z (i+1) := by
  refine ⟨?_,?_,?_⟩
  · intro l
    by_cases hl : j = l
    · subst l
      simpa only [History.extend,ite_true] using (a.groups j).merge b
    simpa only [History.extend,ite_eq_right hl] using a.groups l
  · intro x hx
    rw [extend_total,← sub_sub,Nat.cast_add,Nat.cast_one]
    have hw := pow_le_pow_left₀ (inv_nonneg.mpr (hj.le.trans hl))
      (by simpa only [one_div] using one_div_le_one_div_of_le hj hl : R⁻¹ ≤ (M j)⁻¹) 2
    linarith only [a.energy x hx,he x hx,hw]
  · intro x hx l
    rw [extend_total,← sub_sub]
    by_cases hl : j = l
    · subst l
      simp only [History.extend,ite_true]
      linarith only [he x hx,a.charges x hx j]
    simp only [History.extend,ite_eq_right hl]
    linarith only [he x hx,a.charges x hx l,sq_nonneg ((M j)⁻¹)]

omit [Fintype X] in
lemma block_energy {B : Matrix U (V × W) ℝ} {f : X → V → ℝ} {g : X → W → ℝ}
    {r : U → ℝ} {x : X} {t : ℝ} (hB : Small B) (hf : vnorm (f x) ≤ 1)
    (hg : vnorm (g x) ≤ 1) (ht : 0 ≤ t) (hr : t ≤ r ⬝ᵥ (B *ᵥ prodVec (f x) (g x))) :
    vnorm (r - (Piece.block B f g t).value x)^2 + t^2 ≤ vnorm r^2 := by
  have hn : vnorm (B *ᵥ prodVec (f x) (g x)) ≤ 1 := (vnorm_small hB _).trans (by
    rw [vnorm_prod]
    exact (mul_le_of_le_one_right (vnorm_nn _) hg).trans hf)
  change vnorm (r - (t • B) *ᵥ prodVec (f x) (g x))^2 + t^2 ≤ _
  rw [smul_mulVec,vnorm_sq,dot_sub_sq,← vnorm_sq,← vnorm_sq,dotProduct_smul,smul_eq_mul,
    vnorm_scale,abs_of_nonneg ht,mul_pow]
  linarith only [mul_le_mul_of_nonneg_left hr ht,
    mul_le_mul_of_nonneg_left (pow_le_one₀ (vnorm_nn _) hn (n := 2)) (sq_nonneg t)]

end History
end LogRank.TangentCoarse

