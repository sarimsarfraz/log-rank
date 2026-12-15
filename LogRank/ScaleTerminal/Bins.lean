module
public import LogRank.ScaleTerminal.Small

/-! Consecutive spectral bins. The special bin carries the part replaced by its mean. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleTerminal
open ScaleModel Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleFock
open scoped Classical Matrix Kronecker


abbrev Bin (n : ℕ) := Option (Fin (n-9))

namespace Bin
variable {n k : ℕ} {I : Type} [Fintype I]

def grade : Bin n → ℕ
  | none => 0
  | some j => j.val+10

def index (t : Bin n) := grade t - 1
def cost (t : Bin n) := grade t - 3

lemma card (n : ℕ) : Fintype.card (Bin n) ≤ n+2 := by
  rw [Fintype.card_option,Fintype.card_fin]
  omega

lemma grade_le (t : Bin n) : grade t ≤ n := by
  cases t with
  | none => exact Nat.zero_le _
  | some j => rw [grade]; omega

/-- Two nonconstant slots save four units. With fewer, the grade bound suffices. -/
lemma retained (t : I → Bin n) (hn : 10 ≤ n) (hk : n < k)
    (h : (∑ i, index (t i)) ≤ k) :
    (∑ i, cost (t i)) + 4 ≤ k := by
  let d : I → ℕ := fun i => if t i = none then 0 else 1
  have he : (∑ i, cost (t i)) + 2*(∑ i, d i) = ∑ i, index (t i) := by
    rw [Finset.mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by
      unfold d
      cases t i <;> simp [cost,index,grade]
  by_cases hd : 2 ≤ ∑ i, d i
  · omega
  have hc : (∑ i, cost (t i)) ≤ (n-3) * (∑ i, d i) := by
    rw [Finset.mul_sum]
    exact sum_le_sum fun i _ => by
      unfold d
      cases t i with
      | none => simp [cost,grade]
      | some j => simpa only [Option.some_ne_none,ite_false,mul_one,cost]
          using Nat.sub_le_sub_right (grade_le (some j : Bin n)) 3
  have hl := hc.trans (Nat.mul_le_mul_left _ (show (∑ i, d i) ≤ 1 by omega))
  omega

def allowed (n : ℕ) (T r₀ : ℝ) :=
  univ.filter fun j : Fin (n-9) => r₀ ≤ (T^(j.val+9))⁻¹

def classify (n : ℕ) (T r₀ : ℝ) : Bin n :=
  if h : (allowed n T r₀).Nonempty then some ((allowed n T r₀).max' h) else none

variable {T r₀ : ℝ}

lemma heavy (hn : 10 ≤ n) (h : classify n T r₀ = none) :
    (T^9)⁻¹ ≤ r₀ := by
  refine le_of_not_ge fun hl => ?_
  let j : Fin (n-9) := ⟨0,by omega⟩
  have hm : (allowed n T r₀).Nonempty := ⟨j,mem_filter.mpr ⟨mem_univ _,hl⟩⟩
  simp [classify,hm] at h

lemma upper {j : Fin (n-9)} (h : classify n T r₀ = some j) :
    r₀ ≤ (T^(j.val+9))⁻¹ := by
  unfold classify at h
  split at h
  · rename_i h₀
    obtain rfl := Option.some.inj h
    exact (mem_filter.mp (max'_mem _ h₀)).2
  · contradiction

lemma lower {j : Fin (n-9)} (h : classify n T r₀ = some j)
    (hj : j.val+10 < n) : (T^(j.val+10))⁻¹ ≤ r₀ := by
  refine le_of_not_ge fun hl => ?_
  let k : Fin (n-9) := ⟨j.val+1,by omega⟩
  have hm : k ∈ allowed n T r₀ := mem_filter.mpr ⟨mem_univ _,hl⟩
  have hn : (allowed n T r₀).Nonempty := ⟨k,hm⟩
  have he : (allowed n T r₀).max' hn = j := by simpa [classify,hn] using h
  have hk := (le_max' _ _ hm).trans he.le
  exact Nat.not_succ_le_self j.val hk

end Bin
end LogRank.ScaleTerminal
