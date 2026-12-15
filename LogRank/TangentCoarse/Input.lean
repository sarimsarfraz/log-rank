module
public import LogRank.TangentCoarse.Regular

/-!
# Preparing the nearly uniform input of a search level
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentCoarse
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel TangentQuantum CubePower ScaleNuclear TangentShift
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U V : Type} [Fintype X] [Fintype U] [Fintype V]
    {μ ν : Law X} {y : X → V → ℝ} {K D δ σ a : ℝ}

def lowerScale (K D δ : ℝ) := δ/(1000*(D+1)*(1+log K))

/-- The target of a level. The relaxed variance lower bound also holds for
the output of an optimization, since δ ≤ 1/4. -/
structure Target (μ : Law X) (y : X → V → ℝ) (K D δ a : ℝ) : Prop where
  dim : (Fintype.card V:ℝ) ≤ K^D
  bounded : Bdd μ y 1
  scalar : Scalar μ K a y
  linear : Mixed μ K a y (fun _ (_ : Unit) => 1)
  variance : (δ/10)^2 ≤ μ.E (fun x => vnorm (y x - mean μ y)^2)

/-- A normalized input on a level. No future trial changes the value of u. -/
structure Input (u : Signal μ U) (K D σ a : ℝ) : Prop where
  lower : K^(0.01:ℝ) ≤ (Fintype.card U:ℝ)
  dim : (Fintype.card U:ℝ) ≤ K^D
  scalar : Scalar μ K (a-σ) u.v
  flat : Flat μ u.v (tiny K σ ^ 16)

lemma lowerScale_pos (hk : 2 ≤ K) (hd : 2 ≤ D) (he : 0 < δ) :
    0 < lowerScale K D δ := by
  have hl := log_nonneg (by linarith : 1 ≤ K)
  unfold lowerScale
  positivity

lemma log_size (hk : 2 ≤ K) (hd : 2 ≤ D)
    (hv : (Fintype.card V:ℝ) ≤ K^D) :
    log ((Fintype.card V:ℝ)+1) ≤ (D+1)*(1+log K) := by
  have hl := log_nonneg (by linarith : 1 ≤ K)
  have hk' : 0 < K := by linarith
  have ht : 1 ≤ K^D := one_le_rpow (by linarith) (by linarith)
  calc
    _ ≤ log (2*K^D) := log_le_log (by positivity) (by linarith)
    _ ≤ _ := by
      rw [log_mul (by norm_num) (by positivity),log_rpow hk']
      linarith only [hl,hd,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]

lemma input_room (q : Slack K σ) (hd : 2 ≤ D) (he : 0 < δ)
    (ha : 0.09 ≤ a) (hs : tiny K σ ≤ lowerScale K D δ ^ 2)
    (hv : (Fintype.card V:ℝ) ≤ K^D) :
    4*K^(-a/3)*K^(0.02:ℝ) + 2*lowerScale K D δ ^ 2*log ((Fintype.card V:ℝ)+1) <
      (δ/10)^2 := by
  let c := (D+1)*(1+log K)
  let w := lowerScale K D δ
  have hc : 1 ≤ c := one_le_mul_of_one_le_of_one_le (by linarith)
    (le_add_of_nonneg_right (log_nonneg q.k1))
  have hw : w * c * 1000 = δ := by
    rw [show w = δ/(1000*c) by unfold w c lowerScale; ring]
    field_simp
  have hu : K^(-a/3)*K^(0.02:ℝ) ≤ w^2 := by
    rw [← rpow_add q.k0]
    exact (q.cover (by linarith only [ha,q.le])).trans
      ((pow_le_of_le_one q.lpos.le q.lone (by decide : 100 ≠ 0)).trans hs)
  have hl := log_size q.two hd hv
  change log ((Fintype.card V:ℝ)+1) ≤ c at hl
  have hw' : 0 < w := lowerScale_pos q.two hd he
  calc
    _ ≤ 4*w^2 + 2*w^2*c := by rw [mul_assoc]; gcongr
    _ ≤ 6*w^2*c^2 := by
      linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg w),
        mul_le_mul_of_nonneg_left (le_self_pow₀ hc (by decide : 2 ≠ 0)) (sq_nonneg w)]
    _ < _ := by
      rw [← hw]
      linarith only [mul_pos (sq_pos_of_pos hw') (sq_pos_of_pos (zero_lt_one.trans_le hc))]


theorem Target.flatten (h : Target μ y K D δ a)
    (q : Slack K σ) (hd : 2 ≤ D) (he : 0 < δ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hs : tiny K σ ≤ lowerScale K D δ ^ 2) :
    ∃ (ν : Law X) (U : Type) (_ : Fintype U) (u : Signal ν U)
        (A : Matrix U V ℝ) (w : ℝ),
      Shift μ ν 1 ∧ Input u K D σ a ∧ Fintype.card U ≤ Fintype.card V ∧
      Op A 1 ∧ lowerScale K D δ ≤ w ∧ w ≤ 1 ∧
      Bdd ν (fun x => u.v x - w⁻¹ • (A *ᵥ y x)) (tiny K σ ^ 18) := by
  have hk := q.k0
  have haσ : σ ≤ a := by linarith only [q.le,ha]
  have hv := linear_variance q.two (by linarith only [ha] : 0 < a)
    (q.log_linear haσ) h.bounded h.linear
  have ht := q.lpos.trans_le hs
  obtain ⟨U,hU,b,A,hb,hA,hE,hb',hb'',hl,hd'⟩ := input_flatten
    (by positivity : 0 < K^(0.02:ℝ)) (by positivity) ht h.bounded hv
    ((input_room q hd he ha hs h.dim).trans_le h.variance)
  let w := √((Fintype.card U:ℝ)*b)
  have hb₀ := ht.trans hb'
  have hw : w^2 = (Fintype.card U:ℝ)*b := sq_sqrt hb₀.le
  have hp : 0 < w := sqrt_pos_of_pos hb₀
  have hs' : tiny K σ ≤ w^2 := hw.symm ▸ (hs.trans hb'.le)
  have hy : Bdd μ (fun x => A *ᵥ y x) 1 := fun x hx =>
    (vnorm_small hA.small _).trans (h.bounded x hx)
  obtain ⟨ν,u,hν,hc,hf,hu⟩ := normalize_flat q haσ (by linarith) (hA.scalar h.scalar)
    hy hE hw hp hs'
  have hlow : K^(0.01:ℝ) ≤ (Fintype.card U:ℝ) := by
    refine le_trans ?_ hl
    have hr := (q.cover (by linarith only [q.le] : (-0.01:ℝ) ≤ -σ/1000)).trans
      ((pow_le_of_le_one q.lpos.le q.lone (by decide : 100 ≠ 0)).trans hs)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hr (rpow_nonneg hk.le _))
    rw [← rpow_add hk]
    norm_num
  refine ⟨ν,U,hU,u,A,w,hν,⟨hlow,(Nat.cast_le.mpr hd').trans h.dim,hc,hf⟩,
    hd',hA,le_of_sq_le_sq (hb'.le.trans_eq hw.symm) hp.le,?_,hu⟩
  exact le_of_sq_le_sq (by rw [hw,one_pow]; exact hb'') zero_le_one

lemma Input.future {u : Signal μ U} (h : Input u K D σ a) (q : Slack K σ)
    (ha : 0.09 ≤ a) (ha' : a ≤ 0.20) (hν : Shift μ ν (K^(a-2*σ))) :
    Flat ν u.v (tiny K σ ^ 12) := by
  rw [show a-2*σ = a-σ-σ by ring] at hν
  refine (h.flat.transfer (q.stable (by linarith only [ha,q.le]) (by linarith only [ha',q.pos])
    (signal_bdd u) h.scalar hν)).mono ?_
  linarith only [q.lpow (by decide : 16 ≤ 50),
    q.absorb (by norm_num : (2:ℝ) ≤ 10^6) (by decide : 12 < 16)]

end LogRank.TangentCoarse

