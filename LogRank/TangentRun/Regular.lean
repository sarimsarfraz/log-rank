module
public import LogRank.TangentRun.Half

/-! Regularizing a small set of coordinates and controlling the physical covariance. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentRun
open Entropy PowersEntropy SongZhang SongZhang.Gram ScaleModel ScaleFock ScaleAlgebra CubeJets
open CubePower ScaleNuclear TangentAlgebra TangentSeed TangentFock TangentSpan TangentQuantum TangentArray TangentBudget ScaleTransfer
open Matrix Finset Real
open scoped Classical Matrix ComplexOrder Kronecker

variable {X U V W I J Y : Type} [Fintype X] [Fintype U] [Fintype V] [Fintype W]
    [Fintype I] [Fintype J] [Fintype Y]
    {μ ν ρ η : Law X} {p : Plan} {K C₀ C r s a d : ℝ} {D L₀ L B H J' l j : ℕ}

variable {F : X → Matrix I V ℝ} {P : Mat (V × V)}

/-- A bounded testable source for the full matrix of coefficients. -/
def Regular (p : Plan) (K r : ℝ) (μ : Law X) (F : X → Matrix I V ℝ) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (f : X → J → ℝ), Bdd μ f 1 ∧ Scalar μ K r f ∧
    Mixed μ K r f (fun _ (_ : Unit) => 1) ∧ Observable μ f p.H (fun x => coords (F x))

variable (q : Checks p K C₀ C D L₀ L B H J') (hk : 2 ≤ K)
include q hk

lemma regularize (hreg : Regularization J') (hr : 0 < r) (hr' : r+p.σ ≤ 1)
    {T : X → Matrix (Mono W p.n) V ℝ} (hl : l ≤ p.N*p.T)
    (h : Control p K D l P μ T) :
    ∃ ν, Shift μ ν (K^(r+p.σ)) ∧ Regular p K r ν T := by
  let t := (h.width q hk hl).storage
  have hb := t.unit_bound q.H_pos.le (h.bounded q hl)
  obtain ⟨ν,hn,hs,hm⟩ := q.regular hk hreg hr hr' (t.size.trans (total_le q hk)) hb
  have hh : Shift μ ν (K^(r+p.σ)) := hn
  refine ⟨ν,hh,t.space,t.finite,t.unitField p.H,hb.shift hh,hs,hm,?_⟩
  obtain ⟨M,hM,he⟩ := t.observe q.H_pos.le (h.bounded q hl)
  exact ⟨M,hM,fun x hx => he x (hh.support hx)⟩

lemma stability {f : X → J → ℝ} (hb : Bdd μ f 1) (hs : Scalar μ K r f) (hr : p.σ ≤ r)
    (hc : Shift μ ν (K^(r-p.σ))) (ha : 0 < a) (ha' : a ≤ 8*p.H)
    (ho : Observable μ f a (fun x => coords (F x))) :
    Stable μ ν F p.εcov := by
  have hm : 192/p.σ ≤ log K :=
    le_trans (div_le_div_of_nonneg_right (by norm_num) q.σ_pos.le) q.log_margin
  apply stable_of_scalar ho ha hs hb hk q.σ_pos hr hm hc
  apply le_trans _ (le_trans q.stable (min_le_right _ _))
  have hp : 0 < K := by linarith
  rw [← sq,show ∀ x y : ℝ, x * (2*y) = 2*x*y from fun _ _ => by ring]
  exact mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) (pow_le_pow_left₀ ha.le ha' 2)
    (by positivity) (by norm_num)) (by positivity)

lemma Regular.stable (h : Regular p K r μ F) (hr : 0.12 ≤ r) {M : Mat V} (hm : Op M 8)
    (hn : Shift μ ν (K^(r-p.σ))) : Stable μ ν (fun x => F x * M) p.εcov := by
  obtain ⟨_,_,f,hb,hs,_,ho⟩ := h
  exact stability q hk hb hs (by linarith [q.sigma_small]) hn
    (mul_pos (by norm_num) q.H_pos) le_rfl (observe_right ho hm)

lemma Regular.unit (h : Regular p K r μ F) (hr : 0.12 ≤ r) {M : Mat V} (hm : Op M 8)
    (t : Storage μ (fun x => coords (F x * M)) d)
    (he : μ.E (fun x => fnorm (F x * M)^2) ≤ 1)
    (ha : 8*p.δ ≤ a) (hv : a^2/4 < μ.E (fun x => fnorm (center μ (fun i => F i * M) x)^2)) :
    ∃ ν, Shift μ ν 1 ∧ Bdd ν (t.unitField 2) 1 ∧ Scalar ν K (r-p.σ) (t.unitField 2) ∧
      Mixed ν K (r-p.σ) (t.unitField 2) (fun _ (_ : Unit) => 1) ∧
      p.δ^2 ≤ ν.E (fun x => vnorm (t.unitField 2 x - mean ν (t.unitField 2))^2) := by
  obtain ⟨_,_,f,_,hs,hm',ho⟩ := h
  exact q.restrict_image hk hr hs hm' (observe_half t (observe_right ho hm)) (average_half t he)
    (variance_half t q.δ_pos.le ha hv)

end LogRank.TangentRun
