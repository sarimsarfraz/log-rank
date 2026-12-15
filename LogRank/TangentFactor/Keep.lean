module
public import LogRank.TangentFactor.Extract

/-!
# From an arbitrary product witness to a compressed pair
-/

@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Prune
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleCuts ScaleModel CubePower
open scoped Classical Matrix Kronecker ComplexOrder

variable {X U : Type} [Fintype X] [Fintype U] {μ : Law X}
    {K D e C u w r d : ℝ} {j L G : ℕ}

def cut (w : ℝ) (j : ℕ) := w/(8*j)
def gap (w : ℝ) (j : ℕ) := w/(4*j)

structure Budget (K D e C u w r d : ℝ) (j L G : ℕ) : Prop where
  hk : 2 ≤ K
  hd : 1 ≤ D
  he : 0 < e
  he' : 2*e ≤ 1
  hw : 0 < w
  hw' : w ≤ 1
  hr : 0 < r
  hj : 2 ≤ j
  rank : ((cut w j)⁻¹)^2 ≤ K^D
  reg : (2+log (2+j)+log (2*(2*D))+1/e)^G ≤ log K
  prod : (2+2*D*j+(j:ℝ)+1/e+log (2/(w/16)))^L ≤ log K
  low : 2*(multiplier C (2*D*j) e)^(2*j) * (r⁻¹)^j * u + 2*(w/16)^2 ≤ (w/4)^2
  loss : K^(e/5) + K^(2*e) + log (1/gap w j) ≤ K^(3*e)
  value : d ≤ gap w j

variable {W : Fin j → Type} [∀ i, Fintype (W i)] {F : Matrix (∀ i, W i) U ℝ}

lemma choose_fields (a : X → U → ℝ)
    (h : exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a x) ⬝ᵥ product b|)) :
    ∃ ν : Law X, Shift μ ν (K^(e/5)) ∧ ∃ b : ∀ i, X → W i → ℝ, (∀ i, Bdd ν (b i) 1) ∧
      ∀ x, 0 < ν x → w ≤ |(F *ᵥ a x) ⬝ᵥ product (fun i => b i x)| := by
  obtain ⟨ν,hν,hb⟩ := Shift.on_set h
  have h (x : X) : ∃ b : ∀ i, W i → ℝ, 0 < ν x →
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a x) ⬝ᵥ product b| := by
    by_cases hx : 0 < ν x
    · obtain ⟨b,hb⟩ := hb x hx
      exact ⟨b,fun _ => hb⟩
    exact ⟨0,fun h => False.elim (hx h)⟩
  choose b h using h
  exact ⟨ν,hν,fun i x => b x i,fun i x hx => (h x hx).1 i,fun x hx => (h x hx).2⟩

lemma Budget.keep (hm : Multi C L) (hg : Regularization G)
    (h : Budget K D e C (Fintype.card U) w r d j L G)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (a : CubePower.Signal μ U)
    (hF : Small F)
    (hmarg : ∀ i (z : W i → ℝ), μ.E (fun x => vnorm (contract i z (F *ᵥ a.v x))^2) ≤
      K^(-e/10^5) * vnorm z^2)
    (hp : exp (-(K^(e/5))) ≤ μ.prob (fun x => ∃ b : ∀ i, W i → ℝ,
      (∀ i, vnorm (b i) ≤ 1) ∧ w ≤ |(F *ᵥ a.v x) ⬝ᵥ product b|)) :
    ∃ ρ : Law X, Shift μ ρ (K^(3*e)) ∧ Pair μ ρ a.v r (K^(-e/10^5)) d := by
  obtain ⟨ν,hν,b,hb,hp⟩ := choose_fields a.v hp
  have hk : 0 < K := by linarith only [h.hk]
  have hj : (2:ℝ) ≤ j := by exact_mod_cast h.hj
  have hw := h.hw
  have hc : 0 < cut w j := by unfold cut; positivity
  have hs : 0 < gap w j := by unfold gap; positivity
  let q := fun i => thin (face_small hF i) hc.le
  have hq (i : Fin j) : (Fintype.card (q i).Z:ℝ) ≤ K^(2*D) := by
    rw [two_mul, rpow_add hk]
    refine le_trans ?_ (mul_le_mul h.rank hu (Nat.cast_nonneg _) (by positivity))
    have hsize := mul_le_mul_of_nonneg_left (q i).size (sq_nonneg (cut w j)⁻¹)
    rwa [← mul_assoc,← mul_pow,inv_mul_cancel₀ hc.ne',one_pow,one_mul] at hsize
  obtain ⟨η,hη,hsig,_⟩ := hg (b := 2*e) (a := e) h.hk
    (by linarith only [h.hd] : 1 ≤ 2*D) h.he (by linarith only [h.he]) h.he'
    (by simpa only [Fintype.card_fin,show 2*e-e=e by ring] using h.reg)
    hq ν (fun i => (q i).image (b i))
    (fun i x hx => ((q i).image_bound (hb i) x hx).trans (by norm_num))
  have hy : Shift ν η (K^(2*e)) := hη
  have hb' := fun i => (hb i).shift hy
  have hr := h.hr
  let c := fun i => divide ((q i).image_bound (hb' i)) (show 0 ≤ r⁻¹ by positivity)
  have hDj : 1 ≤ 2*D*j := by nlinarith only [hj,h.hd]
  have hz := (low_product q c hm h.hk hDj h.he (by linarith only [h.he'])
    (by positivity : 0 < w/16) (by linarith only [h.hw']) (by positivity)
    h.prod hF hb' hq hsig).trans h.low
  have ha : Bdd μ a.v 1 := fun x hx => by rw [vnorm_iff zero_le_one,a.unit x hx,one_pow]
  have hsize : w/4 + j * cut w j + j * (gap w j + gap w j) < w := by
    have hj' : (0:ℝ) < j := by linarith only [hj]
    unfold cut gap
    field_simp
    linarith
  obtain ⟨i,ρ,hρ,ht⟩ := choose_factor q c hs hF ((ha.shift hν).shift hy)
    hb' hw.le hsize hz (fun x hx => hp x (hy.support hx))
  refine ⟨ρ, (hν.trans hy).step hρ h.loss,extract (q i) (c i) (face_small hF i) hr
    (by positivity) h.value hρ (hb' i) ?_ ht⟩
  exact fun z => by simpa only [face_test] using hmarg i z

end LogRank.TangentArity.Prune

