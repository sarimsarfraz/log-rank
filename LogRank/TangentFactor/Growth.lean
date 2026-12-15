module
public import LogRank.TangentFactor.Power

/-!
# Two polynomial thresholds for the selection argument
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

structure Param (B : ℕ) where
  D : ℝ
  e : ℝ
  m : ℕ
  j : ℕ
  hd : 1 ≤ D
  he : 0 < e
  he' : e ≤ 1/10
  hj : 2 ≤ j
  hj' : (j:ℝ) ≤ (2+D/e)^B

variable {B : ℕ}

namespace Param
variable (p : Param B)

def R := 2+p.D/p.e
def T := p.R + log p.m
def needM (C : ℝ) := 16*p.j + C*(2*p.D*p.j+1)*(1/p.e)
def Z (A : ℕ) := 8*p.j + (p.j:ℝ)^A*log p.m
def needK (A L G : ℕ) :=
  (2 + (2+p.j) + 2*(2*p.D) + 1/p.e)^G +
    (2+2*p.D*p.j+(p.j:ℝ)+1/p.e+(32+(p.j:ℝ)^A*log p.m))^L +
    (4+2*p.Z A)*(1/p.e)

lemma d0 : 0 < p.D := zero_lt_one.trans_le p.hd
lemma j2 : (2:ℝ) ≤ p.j := by exact_mod_cast p.hj
lemma ed : p.e ≤ p.D := by linarith only [p.he',p.hd]
lemma R2 : 2 ≤ p.R := le_add_of_nonneg_right (div_nonneg p.d0.le p.he.le)
lemma RT : p.R ≤ p.T := le_add_of_nonneg_right (log_natCast_nonneg _)
lemma T2 : 2 ≤ p.T := p.R2.trans p.RT
lemma dR : p.D ≤ p.R :=
  (le_div_self p.d0.le p.he (by linarith only [p.he'])).trans
    (le_add_of_nonneg_left (by norm_num))
lemma eR : 1/p.e ≤ p.R :=
  (div_le_div_of_nonneg_right p.hd p.he.le).trans (le_add_of_nonneg_left (by norm_num))

end Param

structure Scale (B : ℕ) where
  x : Param B → ℝ
  ge : ∀ p, 2 ≤ x p

def lowScale (B : ℕ) : Scale B := ⟨Param.R,Param.R2⟩
def bigScale (B : ℕ) : Scale B := ⟨Param.T,Param.T2⟩
lemma Scale.one (w : Scale B) (p : Param B) : 1 ≤ w.x p := by linarith only [w.ge p]

structure Poly (w : Scale B) (f : Param B → ℝ) : Prop where
  nn : ∀ p, 0 ≤ f p
  bound : ∃ n : ℕ, ∀ p, f p ≤ w.x p ^ n

namespace Poly
variable {w : Scale B} {f g : Param B → ℝ}

lemma c (w : Scale B) {a : ℝ} (ha : 0 ≤ a) : Poly w (fun _ => a) := by
  refine ⟨fun _ => ha,⌈a⌉₊,fun p => (Nat.le_ceil a).trans ?_⟩
  have h : (⌈a⌉₊:ℝ) ≤ (2:ℝ)^⌈a⌉₊ := by exact_mod_cast Nat.lt_two_pow_self.le
  exact h.trans (pow_le_pow_left₀ (by norm_num) (w.ge p) _)

lemma add (h : Poly w f) (h' : Poly w g) : Poly w (fun p => f p + g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := h'.bound
  refine ⟨fun p => add_nonneg (h.nn p) (h'.nn p),n+m+1,fun p => ?_⟩
  have h₁ := (hn p).trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_right n m))
  have h₂ := (hm p).trans (pow_le_pow_right₀ (w.one p) (Nat.le_add_left m n))
  rw [pow_succ]
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_left (w.ge p)
    (pow_nonneg (zero_le_one.trans (w.one p)) (n+m))]

lemma mul (h : Poly w f) (h' : Poly w g) : Poly w (fun p => f p * g p) := by
  obtain ⟨n,hn⟩ := h.bound
  obtain ⟨m,hm⟩ := h'.bound
  refine ⟨fun p => mul_nonneg (h.nn p) (h'.nn p),n+m,fun p => ?_⟩
  rw [pow_add]
  exact mul_le_mul (hn p) (hm p) (h'.nn p) (pow_nonneg (zero_le_one.trans (w.one p)) _)

lemma pow (h : Poly w f) (n : ℕ) : Poly w (fun p => f p ^ n) := by
  obtain ⟨m,hm⟩ := h.bound
  refine ⟨fun p => pow_nonneg (h.nn p) _,m*n,fun p => ?_⟩
  rw [pow_mul]
  exact pow_le_pow_left₀ (h.nn p) (hm p) n

lemma big (h : Poly (lowScale B) f) : Poly (bigScale B) f := by
  obtain ⟨n,hn⟩ := h.bound
  exact ⟨h.nn,n,fun p => (hn p).trans (pow_le_pow_left₀
    (by linarith only [p.R2] : 0 ≤ p.R) p.RT _)⟩

lemma dim : Poly (lowScale B) (fun p => p.D) :=
  ⟨fun p => p.d0.le,1,fun p => p.dR.trans_eq (pow_one _).symm⟩
lemma reciprocal : Poly (lowScale B) (fun p => 1/p.e) :=
  ⟨fun p => one_div_nonneg.mpr p.he.le,1,fun p => p.eR.trans_eq (pow_one _).symm⟩
lemma arity : Poly (lowScale B) (fun p => (p.j:ℝ)) :=
  ⟨fun _ => Nat.cast_nonneg _,B,fun p => p.hj'⟩
lemma degree : Poly (bigScale B) (fun p => log p.m) :=
  ⟨fun _ => log_natCast_nonneg _,1,fun p =>
    (le_add_of_nonneg_left (by linarith only [p.R2] : 0 ≤ p.R)).trans_eq (pow_one _).symm⟩

lemma needM {C : ℝ} (hC : 0 ≤ C) : Poly (lowScale B) (fun p => p.needM C) := by
  have two := c (lowScale B) (by norm_num : (0:ℝ) ≤ 2)
  have t := ((two.mul dim).mul arity).add (c _ zero_le_one)
  exact ((c _ (by norm_num : (0:ℝ) ≤ 16)).mul arity).add (((c _ hC).mul t).mul reciprocal)

lemma needK (A L G : ℕ) : Poly (bigScale B) (fun p => p.needK A L G) := by
  have two := c (bigScale B) (by norm_num : (0:ℝ) ≤ 2)
  have j := arity.big (B := B)
  have r := reciprocal.big (B := B)
  have u := two.mul dim.big
  have a := (((two.add (two.add j)).add (two.mul u)).add r).pow G
  have t := (j.pow A).mul degree
  have b := ((((two.add (u.mul j)).add j).add r).add
    ((c _ (by norm_num : (0:ℝ) ≤ 32)).add t)).pow L
  have z := ((c _ (by norm_num : (0:ℝ) ≤ 8)).mul j).add t
  exact (a.add b).add (((c _ (by norm_num : (0:ℝ) ≤ 4)).add (two.mul z)).mul r)

end Poly

end LogRank.TangentArity.Prune

