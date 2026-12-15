module
public import LogRank.ScaleModel.Readable

/-! Reduction of bounded mixed tests to scalar tests on a packed power. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


open ScaleTransfer
variable {X U V H : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype H]
  {μ ν : Law X} {Y K R r s c : ℝ} {a b n : ℕ}
  {g : X → U → ℝ} {v : X → V → ℝ} {w : X → H → ℝ}

def scalarOne (X : Type) : X → Unit → ℝ := fun _ _ => 1

lemma scalarOne_unit (μ : Law X) : Bdd μ (scalarOne X) 1 :=
  fun x _ => by simp [scalarOne,vnorm,dotProduct]

lemma Readable.pad (hv : Readable μ g Y a b v) (hY : 1 ≤ Y)
    (ho : Readable μ g Y 1 1 (scalarOne X)) (ha : a ≤ n) :
    Readable μ g Y n (b+n) v := by
  let f := fun i : V => (i,fun _ : Fin (n-a) => ())
  have hf : Function.Injective f := fun _ _ h => congrArg Prod.fst h
  have ht := (hv.pair (ho.power (n-a))).contract (Op.push hf).transpose
  simp only [mul_one,Nat.add_sub_of_le ha] at ht
  refine (ht.mono hY (Nat.add_le_add_left (Nat.sub_le _ _) _)).congr ?_
  intro x _
  funext i
  rw [push_tr_apply]
  simp [f,prodVec,power_apply,scalarOne]

def Observable (μ : Law X) (g : X → U → ℝ) (R : ℝ) (v : X → V → ℝ) : Prop :=
  ∃ A : Matrix V U ℝ, Op A R ∧ ∀ x, 0 < μ x → A *ᵥ g x = v x

lemma scaled_tails {f y : X → ℝ} (h : Tails μ K r y) (hR : 0 < R)
    (hr : R^2*K^s ≤ K^r) (he : ∀ x, 0 < μ x → f x = R*y x) : Tails μ K s f := by
  intro t ht
  have hm := μ.E_congr he
  rw [Law.E_mul_left] at hm
  refine (Stretched.prob_mono_on μ ?_).trans ((h (t/R) (div_pos ht hR)).trans ?_)
  · intro x hx hh
    rw [hm,he x hx,← mul_sub,abs_mul,abs_of_pos hR] at hh
    rwa [div_lt_iff₀ hR,mul_comm]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_mul,neg_mul,neg_le_neg_iff,div_pow,← mul_div_assoc,le_div_iff₀
    (by positivity : 0 < R^2)]
  calc
    _ = R^2*K^s*t^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hr (sq_nonneg _)

lemma Observable.dot (hv : Observable μ g R v) (hw : Observable μ g R w)
    {A : Matrix V H ℝ} (ha : Op A 1) :
    ∃ B : Mat U, Op B (R*R) ∧ ∀ x, 0 < μ x →
      v x ⬝ᵥ A *ᵥ w x = g x ⬝ᵥ B *ᵥ g x := by
  obtain ⟨C,hc,hv'⟩ := hv
  obtain ⟨D,hd,hw'⟩ := hw
  refine ⟨_,hc.transpose.comp (ha.on_left hd),?_⟩
  exact fun x hx => by rw [← mulVec_mulVec,← mulVec_mulVec,mv_dot Cᵀ,transpose_transpose,
    hv' x hx,hw' x hx]

lemma Observable.mixed (hv : Observable μ g R v) (hw : Observable μ g R w)
    (hg : Scalar μ K r g) (hR : 0 < R) (hr : R^4*K^s ≤ K^r) :
    Mixed μ K s v w := by
  intro A ha
  obtain ⟨B,hb,he⟩ := hv.dot hw (Op.of_small ha)
  have hi := (hb.scale (by positivity : 0 ≤ (R*R)⁻¹)).mono
    (le_of_eq (inv_mul_cancel₀ (by positivity : R*R ≠ 0)))
  apply scaled_tails (hg _ hi.small) (mul_pos hR hR) (by rwa [show (R*R)^2 = R^4 by ring])
  intro x hx
  rw [he x hx]
  change _ = R*R * (g x ⬝ᵥ (((R*R)⁻¹ • B) *ᵥ g x))
  rw [smul_mulVec,dotProduct_smul,smul_eq_mul,mul_inv_cancel_left₀ (by positivity)]

lemma Observable.stable (hv : Observable μ g R v) (hw : Observable μ g R w)
    (hg : Scalar μ K r g) (hb : Bdd μ g 1)
    (hK : 2 ≤ K) (hc : 0 < c) (hc' : c ≤ r) (hs : 192/c ≤ log K)
    (hn : Shift μ ν (K^(r-c))) {A : Matrix V H ℝ} (ha : Op A 1) (hR : 0 < R) :
    |ν.E (fun x => v x ⬝ᵥ (A *ᵥ w x)) - μ.E (fun x => v x ⬝ᵥ (A *ᵥ w x))| ≤
      R*R * (2*K^(-c/3)) := by
  obtain ⟨B,hB,he⟩ := hv.dot hw ha
  rw [ν.E_congr (fun x hx => he x (hn.support hx)),μ.E_congr he]
  exact mixed_stable hg hb hb hK hc hc' hs hn hB (mul_pos hR hR)

end LogRank.ScaleModel
