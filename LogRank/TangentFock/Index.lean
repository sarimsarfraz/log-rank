module
public import LogRank.ScaleFock.Main
public import LogRank.ScaleModel.Operator

/-! An orthogonal coordinate for each monomial of total degree at most n. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentFock
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {W U V I J : Type} [Fintype W] [Fintype U] [Fintype V] [Fintype I] [Fintype J]
  {a b n k : ℕ}

/-- A monomial is indexed by its multiplicities. -/
@[ext] structure Mono (W : Type) [Fintype W] (n : ℕ) where
  val : W → ℕ
  le : ∑ w, val w ≤ n

namespace Mono

def deg (x : Mono W n) : ℕ := ∑ w, x.val w

def index (x : Mono W n) (w : W) : Fin (n+1) :=
  ⟨x.val w,Nat.lt_succ_of_le ((single_le_sum (f := x.val) (fun _ _ => Nat.zero_le _)
    (mem_univ w)).trans x.le)⟩

instance : Fintype (Mono W n) :=
  Fintype.ofInjective index fun _ _ h => Mono.ext (funext fun w => congrArg Fin.val (congrFun h w))

def unit (W : Type) [Fintype W] (n : ℕ) : Mono W n := ⟨fun _ => 0, by simp⟩

@[simp] lemma deg_unit : (unit W n).deg = 0 := by simp [deg,unit]

def times (x : Mono W a) (y : Mono W b) : Mono W (a+b) :=
  ⟨fun w => x.val w + y.val w, by rw [sum_add_distrib]; exact Nat.add_le_add x.le y.le⟩

@[simp] lemma deg_times (x : Mono W a) (y : Mono W b) :
    (times x y).deg = x.deg + y.deg := by simp only [deg,times,sum_add_distrib]

def weight (x : Mono W n) : ℝ := √((∏ w, (x.val w).factorial : ℕ):ℝ)

lemma weight_pos (x : Mono W n) : 0 < x.weight := by
  unfold weight
  exact sqrt_pos_of_pos (Nat.cast_pos.mpr (prod_pos (fun _ _ => Nat.factorial_pos _)))

def exponent (x : Mono W n) : W →₀ ℕ := Finsupp.equivFunOnFinite.symm x.val

lemma exp_val (x : Mono W n) (w : W) : x.exponent w = x.val w := by
  exact congrFun (Finsupp.equivFunOnFinite.apply_symm_apply x.val) w

lemma exp_inj : Function.Injective (exponent : Mono W n → W →₀ ℕ) :=
  fun _ _ h => Mono.ext (Finsupp.equivFunOnFinite.symm.injective h)

lemma exp_times (x : Mono W a) (y : Mono W b) :
    (x.times y).exponent = x.exponent + y.exponent := by
  ext w
  rw [Finsupp.add_apply,exp_val,exp_val,exp_val]
  rfl

lemma weight_sq (x : Mono W n) : x.weight^2 = factorial x.exponent := by
  simp only [weight,factorial,exp_val,sq_sqrt (Nat.cast_nonneg _)]

def level (x : Mono W n) : Fin (n+1) := ⟨x.deg,Nat.lt_succ_of_le x.le⟩

lemma word_exists (x : Mono W n) : ∃ z : Fin x.level.val → W, counts z = x.exponent := by
  have he : x.level.val = x.exponent.sum (fun _ k => k) := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [level,deg,exp_val]
  rw [he]
  exact exists_word _

def word (x : Mono W n) := x.word_exists.choose

lemma word_counts (x : Mono W n) : counts x.word = x.exponent := x.word_exists.choose_spec

end Mono

end LogRank.TangentFock
