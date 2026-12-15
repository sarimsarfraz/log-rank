module
public import LogRank.ScaleCuts.Greedy

/-! A finite coordinate grid on any subset of the Euclidean unit ball. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

def resolution (d : ℕ) (R : ℝ) := (d+1:ℝ)*R
def width (d : ℕ) (R : ℝ) := ⌊2 * resolution d R⌋₊ + 1

def code (R : ℝ) (u : U → ℝ) : U → ℕ :=
  fun i => ⌊(1+u i)*resolution (Fintype.card U) R⌋₊

lemma coordinate (hu : vnorm u ≤ 1) (i : U) : |u i| ≤ 1 := by
  have h := (vnorm_iff zero_le_one).mp hu
  rw [dot_sq] at h
  exact le_of_sq_le_sq (by
    rw [sq_abs]
    exact (single_le_sum (f := fun j => u j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans h) zero_le_one

lemma width_le (d : ℕ) (hR : 0 ≤ R) :
    (width d R : ℝ) ≤ 2 * ((d:ℝ)+1)*R + 1 := by
  rw [width,Nat.cast_succ]
  have h := Nat.floor_le (by unfold resolution; positivity : 0 ≤ 2 * resolution d R)
  unfold resolution at *
  linarith

lemma code_lt (hu : vnorm u ≤ 1) (hR : 0 ≤ R) (i : U) :
    code R u i < width (Fintype.card U) R := by
  apply Nat.lt_succ_of_le
  exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
    (by linarith only [(abs_le.mp (coordinate hu i)).2]) (by unfold resolution; positivity))

lemma code_close {u' : U → ℝ} (hR : 0 < R) (hu : vnorm u ≤ 1) (hu' : vnorm u' ≤ 1)
    (h : code R u = code R u') : R * vnorm (u-u') ≤ 1 := by
  let d := (Fintype.card U:ℝ)
  let a := resolution (Fintype.card U) R
  have hd : 0 ≤ d := Nat.cast_nonneg _
  have ha : 0 < a := by unfold a resolution; positivity
  have hh (i : U) : ((u-u') i)^2 * a^2 ≤ 1 := by
    have h₁ : 0 ≤ 1 + u i := by linarith only [(abs_le.mp (coordinate hu i)).1]
    have h₂ : 0 ≤ 1 + u' i := by linarith only [(abs_le.mp (coordinate hu' i)).1]
    have h₃ : ⌊(1+u i)*a⌋₊ = ⌊(1+u' i)*a⌋₊ := congrFun h i
    have h₄ := Nat.floor_le (mul_nonneg h₁ ha.le)
    have h₅ := Nat.floor_le (mul_nonneg h₂ ha.le)
    have h₆ := Nat.lt_floor_add_one ((1+u i)*a)
    have h₇ := Nat.lt_floor_add_one ((1+u' i)*a)
    rw [h₃] at h₄ h₆
    rw [Pi.sub_apply,← mul_pow]
    have he : |(u i-u' i)*a| ≤ 1 := abs_le.mpr ⟨by linarith,by linarith⟩
    simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) he 2
  have hsum : vnorm (u-u')^2 * a^2 ≤ d := by
    rw [vnorm_sq,dot_sq,sum_mul]
    simpa only [sum_const,card_univ,nsmul_eq_mul,mul_one] using
      sum_le_sum (s := univ) fun i _ => hh i
  have h₀ : vnorm (u-u')^2 * a^2 ≤ (d+1)^2 :=
    hsum.trans (by nlinarith)
  have hb : vnorm (u-u') * ((d+1)*R) ≤ d+1 :=
    le_of_sq_le_sq (by rw [mul_pow]; exact h₀) (by positivity)
  apply le_of_mul_le_mul_left _ (show 0 < d+1 by positivity)
  linarith only [hb]

theorem net (hR : 0 < R) (B : (U → ℝ) → Prop) (hB : ∀ u, B u → vnorm u ≤ 1) :
    ∃ (I : Type) (_ : Fintype I) (w : I → U → ℝ),
      Fintype.card I ≤ width (Fintype.card U) R ^ Fintype.card U ∧
      (∀ i, B (w i)) ∧ ∀ u, B u → ∃ i, R * vnorm (w i - u) ≤ 1 := by
  let G := Fintype.piFinset fun _ : U => range (width (Fintype.card U) R)
  let S := G.filter fun t => ∃ u, B u ∧ code R u = t
  have hh (i : S) : ∃ u, B u ∧ code R u = i.val := (mem_filter.mp i.property).2
  choose w hw he using hh
  refine ⟨S,inferInstance,w,?_,hw,fun u hu => ?_⟩
  · rw [Fintype.card_coe]
    refine (card_filter_le _ _).trans_eq ?_
    simp [G,Fintype.card_piFinset]
  · have hmem : code R u ∈ S := mem_filter.mpr
      ⟨Fintype.mem_piFinset.mpr fun i => mem_range.mpr (code_lt (hB u hu) hR.le i),
        u,hu,rfl⟩
    let i : S := ⟨_,hmem⟩
    exact ⟨i,code_close hR (hB _ (hw i)) (hB u hu) (he i)⟩

end LogRank.ScaleCuts
