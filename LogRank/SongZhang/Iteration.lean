module
public import LogRank.SongZhang.Descent
public import LogRank.SongZhang.Refinement
public import LogRank.SongZhang.LastSpec
public import LogRank.SongZhang.Transport

/-! Joint descent of row log volume and posterior information. -/
@[expose] public section
noncomputable section
namespace LogRank.SongZhang.Gram
open Entropy PowersEntropy Matrix Finset Real
open scoped Classical Matrix ComplexOrder

variable {X Y ι Z : Type} [Fintype X] [Fintype Y] [Fintype ι] [Fintype Z]
  [DecidableEq X] [DecidableEq ι]

/-- The scale and a potential witnessing the overlap bound. -/
structure Engine (s : System X Y ι) (r : Scale) (b : Budget r) where
  hd : s.d ≤ r.n
  F : Law X → Mat ι → ℝ
  start : ∀ p, F p 1 ≤ b.C*s.d*log (2*s.d)^2
  progress : ∀ (p : Law X) (D : Mat ι), D.PosDef → Dom 1 D →
    0 ≤ F p D ∧
    (1/2 ≤ p.prob (Ready s.geometry.J r.t D) ∨
      ∃ (u c : ℝ) (hc : 0 ≤ c), 0 ≤ u ∧ u ≤ b.C*s.d^8 ∧ c ≤ b.C*r.t*log (2*s.d) ∧
        p.E (fun x => F ((gaussian p s.geometry.z hc).post x)
          (update s.geometry.J r.t u D x)) ≤
          F p D - (1 + F p D)/(b.C*log (2*s.d)^2))

namespace Engine
variable {s : System X Y ι} {r : Scale} {b : Budget r} (a : Engine s r b)

include a in
lemma log_dim : log (2*s.d) ≤ r.L :=
  log_le_log (by linarith [s.dpos]) (mul_le_mul_of_nonneg_left a.hd (by norm_num))

def rate (_a : Engine s r b) : ℝ := b.C*log (2*s.d)^2

lemma rate_pos : 0 < a.rate := by
  have h : 0 < log (2*s.d) := log_pos (by linarith [s.done])
  have := b.pos
  unfold rate
  positivity

def score (p : Law X) (D : Mat ι) (o : Obs s.ν Z) : ℝ :=
  price a.rate b.information (a.F p D) (p.KL s.μ + o.cost)

/-- The covariance term is paid out of a fraction of the score drop
at each step. This avoids tracking a list of the selected anchors. -/
def valid (p : Law X) (D : Mat ι) (o : Obs s.ν Z) : Prop :=
  p.AC s.μ ∧ (∀ x, 0 < p x → s.good r.w x) ∧ D.PosDef ∧ Dom 1 D ∧
  a.score p D o ≤ b.limit ∧
  (D * o.cov s.v).trace + a.score p D o * b.allowance ≤ s.d + 1

def hasScore (v : ℝ) : Prop :=
  ∃ (p : Law X) (D : Mat ι) (U : Type) (_ : Fintype U) (o : Obs s.ν U),
    a.valid p D o ∧ a.score p D o = v

lemma score_nn {p : Law X} {D : Mat ι} {o : Obs s.ν Z} (h : a.valid p D o) :
    0 ≤ a.score p D o :=
  price_nn a.rate_pos.le b.information_pos.le (a.progress _ _ h.2.2.1 h.2.2.2.1).1
    (add_nonneg (Law.KL_nonneg h.1) o.cost_nn)

lemma initial (hb : s.μ.prob (Bad s.u s.σ (4*r.w) s.Q) ≤ 1/4) :
    ∃ v, a.hasScore v := by
  let p := s.μ.condition (s.good r.w)
  let o := Obs.trivial s.ν
  have h₁ := s.good_mass hb
  have hg : 0 < s.μ.prob (s.good r.w) := by linarith
  have hf := (a.progress p 1 PosDef.one (Dom.refl _)).1
  have hd : ∀ x, p x ≤ 2*s.μ x := by
    intro x
    refine (s.μ.condition_dom _ hg x).trans (mul_le_mul_of_nonneg_right ?_ (s.μ.nn _))
    rw [inv_le_iff_one_le_mul₀ hg]
    linarith
  have hs : a.score p 1 o ≤ b.limit := by
    have hi := b.limit_init s.done a.hd (log_nonneg (by linarith [s.done])) a.log_dim
      hf (a.start p)
    have hc : p.KL s.μ ≤ 1 :=
      (Law.KL_le_log (by norm_num : 0 < (2:ℝ)) hd).trans log2_upper
    have hm : b.information⁻¹*(p.KL s.μ) ≤ 1 := by
      rw [← div_eq_inv_mul,div_le_iff₀ b.information_pos,one_mul]
      exact hc.trans b.information_one
    rw [score,price,rate,show o.cost = 0 from Obs.trivial_cost _,add_zero]
    exact (add_le_add le_rfl hm).trans hi
  have ht : ((1 : Mat ι) * o.cov s.v).trace ≤ s.d := by
    rw [Matrix.one_mul]
    exact (o.cov_bound s.hv).trace_le.trans_eq trace_one
  have hu := (mul_le_mul_of_nonneg_right hs b.allowance_pos.le).trans b.trace_total
  refine ⟨_,p,1,Unit,_,o,⟨?_,?_,PosDef.one,Dom.refl _,hs,add_le_add ht hu⟩,rfl⟩
  · exact fun x h => ((s.μ.condition_pos_iff _ hg x).mp h).1
  exact fun x h => ((s.μ.condition_pos_iff _ hg x).mp h).2


include a in
lemma gaussian_bound (p : Law X) (hg : ∀ x, 0 < p x → s.good r.w x)
    {c : ℝ} (hc : 0 ≤ c) (hc' : c ≤ b.C*r.t*log (2*s.d)) :
    (gaussian p s.geometry.z hc).cost ≤ b.information := by
  have he : p.E (fun x => s.geometry.z x ⬝ᵥ s.geometry.z x) ≤ 5 := by
    refine p.E_le_of_forall_le fun x hx => ?_
    rw [Points.z_sq]
    change quad s.W (point s.σ s.u x) / 4 ≤ 5
    linarith [(hg x hx).2]
  exact (gaussian_cost p _ hc a.hd r.n_one).trans (b.row hc hc' a.log_dim he)

lemma new_metric {D : Mat ι} (hd : D.PosDef) (hd' : Dom 1 D) {u : ℝ}
    (hu : 0 ≤ u) (x : X) :
    let D' := update s.geometry.J r.t u D x
    D'.PosDef ∧ Dom 1 D' := by
  have ht := (gram_psd (s.geometry.J x r.t)).smul hu
  refine ⟨hd.add_posSemidef ht,hd'.trans ?_⟩
  intro v
  rw [update,quad_plus]
  exact le_add_of_nonneg_right (quad_nonneg ht _)

include a in
lemma new_trace {U : Type} [Fintype U] {o : Obs s.ν Z} {o' : Obs s.ν U}
    {D : Mat ι} (hd : D.PosDef) {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ b.C*s.d^8)
    (x : X) (h : Dom (o'.cov s.v) (o.cov s.v))
    (hj : ((s.geometry.J x r.t)ᵀ * s.geometry.J x r.t * o'.cov s.v).trace ≤
      40*s.d/r.M) :
    (update s.geometry.J r.t u D x * o'.cov s.v).trace ≤
      (D * o.cov s.v).trace + b.allowance := by
  have he := h.pair hd.posSemidef
  rw [trace_mul_comm,trace_mul_comm _ D] at he
  rw [update,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,smul_eq_mul]
  refine add_le_add he ((mul_le_mul_of_nonneg_left hj hu).trans ?_)
  have hd' := s.dpos
  have hn := r.n_pos
  have hc := b.pos
  have hM := r.M_pos
  have ht := hu'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hd'.le a.hd 8) hc.le)
  calc
    _ ≤ b.C*r.n^8*(40*r.n/r.M) :=
      mul_le_mul ht (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left a.hd (by norm_num)) hM.le) (by positivity) (by positivity)
    _ = b.allowance := by unfold Budget.allowance; ring

lemma ready_risk {p : Law X} {D : Mat ι} {o : Obs s.ν Z} (h : a.valid p D o)
    {i : X} (hi : Ready s.geometry.J r.t D i) :
    o.risk (fun y => s.geometry.s i ⬝ᵥ s.v y) ≤ 1/(64*s.d) := by
  have ht := h.2.2.2.2.2
  have h₁ := a.score_nn h
  have h₂ := mul_nonneg h₁ b.allowance_pos.le
  have h₃ : (D * o.cov s.v).trace ≤ 2*s.d := by linarith [s.done]
  have he := (s.geometry.J_lower i (by linarith [r.t_min] : 2 ≤ 2*r.t)).trans hi
  have hb := he.pair (o.cov_psd s.v)
  rw [trace_mul_comm (projector _),← quad_trace,Obs.cov_eval,
    Matrix.smul_mul,trace_smul,smul_eq_mul] at hb
  refine hb.trans ?_
  change 1/(16*s.d)^2 * _ ≤ _
  have hd := s.dpos
  refine (mul_le_mul_of_nonneg_left h₃ (by positivity)).trans ?_
  field_simp
  linarith

def target (_a : Engine s r b) : Prop :=
  ∃ (A : X → Prop) (B : Y → Prop) (c : ℝ),
    (∀ x y, A x → B y → point s.σ s.u x ⬝ᵥ s.v y = c) ∧
    exp (-(b.coefficient * r.n^(1/3:ℝ) * r.L^7)) ≤ s.μ.prob A * s.ν.prob B

lemma terminal (hf : Last) {p : Law X} {D : Mat ι} {o : Obs s.ν Z}
    (h : a.valid p D o) (hG : 1/2 ≤ p.prob (Ready s.geometry.J r.t D)) : a.target := by
  obtain ⟨A,B,c,hs,hm⟩ := hf s.μ p s.ν s.geometry.s s.v o _ s.hd h.1 s.sign hG
    (fun i hi => a.ready_risk h hi)
  have ht := price_total a.rate_pos.le b.information_pos
    (a.progress _ _ h.2.2.1 h.2.2.2.1).1 h.2.2.2.2.1
  refine ⟨A,B,c,hs,le_trans ?_ hm⟩
  rw [exp_le_exp,neg_le_neg_iff,add_assoc]
  exact b.total ht


variable [DecidableEq Y]

lemma advance (hf : Last) {p : Law X} {D : Mat ι} {o : Obs s.ν Z} (h : a.valid p D o) :
    a.target ∨ ∃ y, a.hasScore y ∧ y ≤ a.score p D o - 1 := by
  obtain ⟨hac,hgood,hpd,hdom,hupper,hbudget⟩ := h
  obtain ⟨hF,hstep⟩ := a.progress p D hpd hdom
  rcases hstep with hG|⟨u,c,hc,hu,hu',hc',hE⟩
  · exact Or.inl (a.terminal hf ⟨hac,hgood,hpd,hdom,hupper,hbudget⟩ hG)
  right
  let obs := gaussian p s.geometry.z hc
  let next := update s.geometry.J r.t u D
  have hm (x) : (next x).PosDef ∧ Dom 1 (next x) :=
    new_metric (s := s) (r := r) hpd hdom hu x
  have hn (x) : 0 ≤ a.F (obs.post x) (next x) :=
    (a.progress _ _ (hm x).1 (hm x).2).1
  obtain ⟨x,hx,hgain⟩ := choose_gain obs rfl s.μ (fun x => a.F (obs.post x) (next x))
    hF a.rate_pos b.information_pos hn hE (a.gaussian_bound p hgood hc hc')
  have hp : (obs.post x).AC p := obs.ac hx
  obtain ⟨U,inst,o',hcov,hcost,hJ⟩ := s.refine_anchor r x a.hd (hgood x hx) o
  have h' : a.score (obs.post x) (next x) o' ≤ a.score p D o - 1 :=
    price_add b.information_pos (hcost.trans (add_le_add le_rfl b.column)) hgain
  have ht := a.new_trace hpd hu hu' x hcov hJ
  refine ⟨_,⟨obs.post x,next x,U,inst,o',?_,rfl⟩,h'⟩
  refine ⟨hp.trans hac,fun i hi => hgood i (hp i hi),(hm x).1,(hm x).2,
    by linarith only [h',hupper],?_⟩
  change (next x * o'.cov s.v).trace ≤ _ at ht
  linarith only [ht,hbudget,mul_le_mul_of_nonneg_right h' b.allowance_pos.le]

theorem finish (hf : Last)
    (hb : s.μ.prob (Bad s.u s.σ (4*r.w) s.Q) ≤ 1/4) : a.target := by
  apply descend a.hasScore (a.initial hb)
  · rintro _ ⟨p,D,U,inst,o,h,rfl⟩
    exact a.score_nn h
  rintro _ ⟨p,D,U,inst,o,h,rfl⟩
  exact a.advance hf h

end Engine
end LogRank.SongZhang.Gram
