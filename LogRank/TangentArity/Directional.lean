module
public import LogRank.TangentArity.Upper
public import LogRank.TangentArity.Room

/-! Uniform concentration of contractions in a thin subspace. -/
@[expose] public section
noncomputable section
namespace LogRank.TangentArity.Cut
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open ScaleTransfer ScaleModel CubePower
open scoped Classical Matrix ComplexOrder Kronecker


variable {X V Z Y E : Type} [Fintype X] [Fintype V] [Fintype Z] [Fintype Y] [Fintype E]
  {μ : Law X} {a : Signal μ V} {P q k : ℝ} {T : Matrix (Z × Y) V ℝ}
  {A : Matrix Y E ℝ} {U : Matrix Z E ℝ}

lemma inspectFront_op (h : Op T q) (z : Z → ℝ) (hz : vnorm z ≤ 1) :
    Op (inspectFront T z) q := by
  refine ⟨h.nn,fun v => ?_⟩
  rw [inspectFront_act]
  simpa only [mul_one] using (block_op (h.apply v)).transpose.eval hz

lemma norm_lip (h : Room k q) (g : Op A q) {v w : E → ℝ}
    (hv : vnorm v ≤ 1) (hw : vnorm w ≤ 1) (hd : vnorm (v-w) ≤ 1/q^16) :
    |vnorm (A *ᵥ v)^2 - vnorm (A *ᵥ w)^2| ≤ 1/q^8 := by
  have hp := h.pos
  have he (x y : Y → ℝ) : vnorm x^2 - vnorm y^2 = (x-y) ⬝ᵥ (x+y) := by
    rw [vnorm_sq,vnorm_sq,sub_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm x y]
    ring
  rw [he]
  refine (dot_bound _ _).trans ?_
  rw [← mulVec_sub,← mulVec_add]
  refine (mul_le_mul (g.eval hd) (g.eval ((vnorm_add _ _).trans (add_le_add hv hw)))
    (vnorm_nn _) (by positivity)).trans ?_
  have hq : 2 ≤ q^6 := (by linarith only [h.size] : 2 ≤ q).trans
    (by simpa using h.mono (show 1 ≤ 6 by decide))
  field_simp
  linarith only [hq]

def direction (T : Matrix (Z × Y) V ℝ) (U : Matrix Z E ℝ) (a : Signal μ V)
    (w : E → ℝ) (x : X) := vnorm ((block T (a.v x))ᵀ *ᵥ (U *ᵥ w))^2

lemma direction_lip (h : Room k q) (ht : Op T q) (hu : Op U 1) {v w : E → ℝ}
    (hv : vnorm v ≤ 1) (hw : vnorm w ≤ 1) (hd : vnorm (v-w) ≤ 1/q^16)
    (x : X) (hx : 0 < μ x) :
    |direction T U a v x - direction T U a w x| ≤ 1/q^8 := by
  have hb := block_op (ht.apply (a.v x))
  rw [norm_unit a x hx,mul_one] at hb
  simpa only [direction,← mulVec_mulVec] using norm_lip h (hb.transpose.on_right hu) hv hw hd

lemma direction_tail (h : Room k q) (ht : Op T q) (hu : Op U 1) (hc : Scalar μ k 1 a.v)
    {w : E → ℝ} (hw : vnorm w ≤ 1) :
    μ.prob (fun x => μ.E (direction T U a w) + 1/q^8 < direction T U a w x) ≤
      2 * exp (-k*((1/q^8)/q^2)^2) := by
  have hp := h.pos
  have hv : vnorm (U *ᵥ w) ≤ 1 := by simpa using hu.eval hw
  unfold direction
  simpa only [inspectFront_act] using norm_tail hc (inspectFront_op ht _ hv) hp
    (by positivity : 0 < 1/q^8)

def Accurate (T : Matrix (Z × Y) V ℝ) (U : Matrix Z E ℝ) (a : Signal μ V) (q : ℝ)
    (x : X) : Prop :=
  ∀ w, vnorm w ≤ 1 → direction T U a w x ≤ μ.E (direction T U a w) + 1/q^6

lemma direction_uniform (h : Room k q) (he : (Fintype.card E:ℝ) ≤ q^25)
    (ht : Op T q) (hu : Op U 1) (hc : Scalar μ k 1 a.v) :
    μ.prob (fun x => ¬ Accurate T U a q x) ≤ exp (-(q^80000)) := by
  obtain ⟨I,fI,w,hI,hw,hs⟩ := h.grid he (fun z => vnorm z ≤ 1) (fun _ hz => hz)
  let bad := fun i x => μ.E (direction T U a (w i)) + 1/q^8 < direction T U a (w i) x
  have hp := h.pos
  have hg := Stretched.prob_union_le μ univ bad fun i _ => direction_tail h ht hu hc (hw i)
  rw [card_univ] at hg
  refine (Stretched.prob_mono_on μ ?_).trans ((hg.trans
    (mul_le_mul_of_nonneg_right hI (by positivity))).trans h.gridCost)
  intro x hx hn
  by_contra! hb
  apply hn
  intro v hv
  obtain ⟨i,hi⟩ := hs v hv
  have hl := direction_lip (a:=a) h ht hu (hw i) hv hi
  have hm : μ.E (direction T U a (w i)) ≤ μ.E (direction T U a v) + 1/q^8 := by
    rw [← μ.E_const (1/q^8),← Law.E_add]
    refine μ.E_mono fun y hy => ?_
    exact sub_le_iff_le_add'.mp (abs_le.mp (hl y hy)).2
  have hr : 3*(1/q^8) ≤ 1/q^6 := by
    have hq : 3 ≤ q^2 := (by linarith only [h.size] : 3 ≤ q).trans
      (by simpa using h.mono (show 1 ≤ 2 by decide))
    field_simp
    exact hq
  have hh : direction T U a (w i) x ≤ μ.E (direction T U a (w i)) + 1/q^8 :=
    le_of_not_gt (hb i (mem_univ _))
  linarith only [hh,hm,hr,(abs_le.mp (hl x hx)).1]

end LogRank.TangentArity.Cut
