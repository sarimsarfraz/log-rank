module
public import LogRank.ScaleCuts.Response

/-! Short real lists controlling complex matrix pencils. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleCuts
open ScaleTransfer Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

open ScaleTransfer.Coord
open ScaleModel (Op)

variable {X U V Z W I J : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype Z]
  [Fintype W] [Fintype I] [Fintype J] {A : Matrix Z (U × V) ℝ}
  {u : U → ℝ} {v : V → ℝ} {C D K R a p b ε M : ℝ} {L : ℕ}

def Bad (A : Matrix Z (U × V) ℝ) (M : ℝ) (u : U → ℝ) : Prop :=
  vnorm u ≤ 1 ∧ ∃ v : V → ℝ, vnorm v ≤ 1 ∧ M < pulse A u v

lemma pulse_close (hA : Bound A R) (hv : vnorm v ≤ 1)
    {w : U → ℝ} (hr : 0 ≤ R) (hw : R * vnorm (w-u) ≤ 1) :
    pulse A w v ≤ pulse A u v + 1 := by
  have he : prodVec w v = prodVec u v + prodVec (w-u) v := by
    ext; simp only [prodVec,Pi.add_apply,Pi.sub_apply]; ring
  rw [pulse,he,mulVec_add]
  apply (ScaleModel.vnorm_add _ _).trans
  refine add_le_add le_rfl ((hA _).trans ?_)
  rw [vnorm_prod,← mul_assoc]
  exact (mul_le_of_le_one_right (mul_nonneg hr (vnorm_nn _)) hv).trans hw

lemma cover_real (h : LinearTransfer C L) (hC : 0 ≤ C)
    (hk : 2 ≤ K) (hD : 1 ≤ D) (hR : 4 ≤ R) (ha : 0 < a) (ha' : a ≤ 1)
    (hL : (2+D+1/a+log (2*R))^L ≤ log K)
    (hL' : (2+D+1/a+log (2*R))^16 ≤ log K)
    (hu : (Fintype.card U:ℝ) ≤ K^D) (hv : (Fintype.card V:ℝ) ≤ K^D)
    (hz : (Fintype.card Z:ℝ) ≤ K^D) (hA : Bound A R) :
    ∃ P : Finset (V → ℝ), (P.card:ℝ) ≤ exp (K^a) ∧ (∀ v ∈ P, vnorm v ≤ 1) ∧
      ∀ u : U → ℝ, vnorm u ≤ 1 →
        (∀ v ∈ P, pulse A u v ≤ 4) →
        ∀ v : V → ℝ, pulse A u v ≤ 8 * multiplier C D a * vnorm v := by
  have hR₀ : 0 < R := by linarith
  have h₁ : 1 ≤ 1/a := (one_le_div ha).mpr ha'
  have h₂ : 0 ≤ log R := log_nonneg (by linarith)
  have h₃ : log R ≤ log (2*R) := log_le_log hR₀ (by linarith)
  have hr : Room K a (2+D+1/a+log (2*R)) :=
    ⟨hk,ha,by linarith,by linarith,hL'⟩
  let m := 8 * multiplier C D a
  obtain ⟨I,_,w,hcard,hw,hn⟩ := net hR₀ (Bad A m) (fun _ hh => hh.1)
  choose v hgood hlarge using fun i => (hw i).2
  let p := exp (-(K^(a/3)))
  have ht : Responds (fun v => vnorm v ≤ 1) (fun i y => 8 < pulse A (w i) y) p := by
    intro S hS
    exact hit h hC hk hD hR ha ha' hL hu hv hz hA (Law.uniform S)
      (fun i => w i.val) (fun i => v i.val)
      (fun i _ => ⟨(hw _).1,hgood _,hlarge _⟩)
  have hsize : ((univ : Finset I).card:ℝ) < exp ((⌊exp (K^a)⌋₊:ℝ) * p) := by
    rw [card_univ]
    apply lt_of_le_of_lt (Nat.cast_le.mpr hcard)
    rw [Nat.cast_pow]
    exact hr.grid hD (by linarith) hR (by linarith) hu
  obtain ⟨P,hP,hvP,hF⟩ := hitting ht _ _ hsize
  refine ⟨P,(Nat.cast_le.mpr hP).trans (Nat.floor_le (exp_pos _).le),hvP,?_⟩
  intro u hunit htest
  apply scale_right
  intro y hy
  by_contra! hy'
  obtain ⟨i,hi⟩ := hn u ⟨hunit,y,hy,hy'⟩
  obtain ⟨z,hz',hz''⟩ := hF i (mem_univ _)
  linarith only [hz'',pulse_close hA (hvP z hz') hR₀.le hi,htest z hz']

theorem cover (h : LinearTransfer C L) (hC : 0 ≤ C)
    {C' : ℝ} {L' : ℕ} (hc : C+16 ≤ C') (hl : L ≤ L') (hn : 16 ≤ L') :
    Cover C' L' := by
  intro U V Z _ _ _ K D R a hk hD hR ha ha' hL hu hv hz A hA
  have hb : 1 ≤ 2+D+1/a+log (2*R) := by
    linarith only [hD,one_div_pos.mpr ha,log_nonneg (by linarith : 1 ≤ 2*R)]
  obtain ⟨P,hP,hvP,hF⟩ := cover_real h hC hk hD hR ha ha'
    ((pow_le_pow_right₀ hb hl).trans hL) ((pow_le_pow_right₀ hb hn).trans hL) hu hv hz hA
  refine ⟨P,hP,hvP,fun u hunit htest v => ?_⟩
  apply (pass_left (M := 8*multiplier C D a) (by unfold multiplier; positivity)
    hF u hunit htest v).trans
  exact mul_le_mul_of_nonneg_right ((multiplier_step C hD ha ha').trans
    (multiplier_mono hc hD ha)) (cnorm_nn _)

end LogRank.ScaleCuts
