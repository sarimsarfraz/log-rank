module
public import LogRank.ScaleModel.Expression

/-! Padding low arities, composing maps, and preserving partial bounds. -/
@[expose] public section
noncomputable section
namespace LogRank.ScaleModel
open Entropy PowersEntropy CubeJets SongZhang SongZhang.Gram Matrix Finset Real ScaleAlgebra
open scoped Classical Matrix Kronecker


variable {X Z V U H : Type} [Fintype X] [Fintype Z] [Fintype V] [Fintype U] [Fintype H]
  {μ : Law X} {p q : ℕ} {f : X → Z → ℝ} {d e P S M : ℝ}

lemma Op.caps {A : Coeff p U H Z} (ha : Op A P) {u : U → ℝ} (hu : vnorm u ≤ 1)
    (hs : 1 ≤ S) : Caps A u (2^p * P) S := by
  intro i hi
  apply (ha.jet _ hi).mono
  have ht : vnorm u^(p-i) ≤ S^i :=
    (pow_le_one₀ (vnorm_nn _) hu).trans (one_le_pow₀ hs)
  rw [mul_assoc]
  exact mul_le_mul (choose_bound _ _) (mul_le_mul_of_nonneg_left ht ha.nn)
    (mul_nonneg ha.nn (pow_nonneg (vnorm_nn _) _)) (by positivity)

def padFactor (q : ℕ) := ((q:ℝ)+1)^2 * 4^q

lemma padFactor_one (q : ℕ) : 1 ≤ padFactor q :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by simp : (1:ℝ)≤q+1)) (one_le_pow₀ (by norm_num))

lemma Expressed.pad (h : Expressed μ p f d e P S) (hs : 1 ≤ S) (hq : p ≤ q) :
    Expressed μ q f (d+1) e (padFactor q * P) (S*2) := by
  obtain ⟨U,H,_,_,A,u,g,hU,hH,hu,hg,ha⟩ := h
  obtain ⟨B,hb,he⟩ := Rep.scalar (scalarCoord_norm U) (q-p) H
  let C := compose (pre A (tailCoord U)) B (Nat.add_sub_of_le hq)
  refine ⟨Option U,H,inferInstance,inferInstance,C,fun x => padVec (u x),g,?_,hH,
    fun x hx => padVec_unit (hu x hx),hg,?_⟩
  · simpa using add_le_add_left hU 1
  intro x hx
  have ht : Caps A (tailCoord U *ᵥ padVec (u x)) P S := by
    rw [tailCoord_apply]
    exact (ha x hx).1
  have hl := ht.pre (tailCoord_op U)
  have hr := hb.caps (padVec_unit (hu x hx)) (show 1 ≤ S*2 by linarith only [hs])
  refine ⟨(hl.mul hr (by positivity) (Nat.add_sub_of_le hq)).mono ?_ (by positivity) le_rfl, ?_⟩
  · rw [padFactor, ← mul_pow, show (2:ℝ)*2 = 4 by norm_num,
      mul_comm P, ← mul_assoc, sq]
    have ht' := ht.nn
    have h' := Nat.sub_le q p
    gcongr
    norm_num
  · unfold C
    simp only [atPower_compose, atPower_pre, tailCoord_apply, he, scalarCoord_apply,
      one_pow, one_smul, Matrix.mul_one]
    exact (ha x hx).2

/-- Two independent repeated low variables sharing the same slot type after doubling. -/
def together (u : U → ℝ) (v : V → ℝ) : U ⊕ V → ℝ :=
  Sum.elim (fun i => u i / 2) (fun j => v j / 2)

def leftProj (U V : Type) : Matrix U (U ⊕ V) ℝ := (2:ℝ) • (push Sum.inl)ᵀ

def rightProj (U V : Type) : Matrix V (U ⊕ V) ℝ := (2:ℝ) • (push Sum.inr)ᵀ

lemma leftProj_op (U V : Type) [Fintype U] [Fintype V] : Op (leftProj U V) 2 := by
  unfold leftProj
  simpa only [mul_one] using (Op.push (f := (Sum.inl : U → U ⊕ V))
    Sum.inl_injective).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma rightProj_op (U V : Type) [Fintype U] [Fintype V] : Op (rightProj U V) 2 := by
  unfold rightProj
  simpa only [mul_one] using (Op.push (f := (Sum.inr : V → U ⊕ V))
    Sum.inr_injective).transpose.scale (show (0:ℝ) ≤ 2 by norm_num)

lemma leftProj_apply (u : U → ℝ) (v : V → ℝ) :
    leftProj U V *ᵥ together u v = u := by
  funext i
  simp [leftProj, together, smul_mulVec, push_tr_apply]
  ring

lemma rightProj_apply (u : U → ℝ) (v : V → ℝ) :
    rightProj U V *ᵥ together u v = v := by
  funext i
  simp [rightProj, together, smul_mulVec, push_tr_apply]
  ring

lemma together_sq (u : U → ℝ) (v : V → ℝ) :
    vnorm (together u v)^2 = vnorm u^2/4 + vnorm v^2/4 := by
  simp only [vnorm_sq, dot_sq, Fintype.sum_sum_type, together, Sum.elim_inl, Sum.elim_inr,
    div_pow, Finset.sum_div]
  norm_num

lemma together_unit {u : U → ℝ} {v : V → ℝ} (hu : vnorm u ≤ 1) (hv : vnorm v ≤ 1) :
    vnorm (together u v) ≤ 1 := by
  rw [vnorm_iff zero_le_one, ← vnorm_sq, together_sq]
  linarith only [pow_le_one₀ (vnorm_nn _) hu (n := 2),pow_le_one₀ (vnorm_nn _) hv (n := 2)]


lemma Expressed.compose {A : Coeff p U H Z} {u : X → U → ℝ} {f : X → H → ℝ} {P' : ℝ}
    (h : Expressed μ q f d e P' S)
    (hu : Bdd μ u 1) (ha : ∀ x, 0 < μ x → Caps A (u x) P S)
    (hv : ∀ x, 0 < μ x → Op (atPower A (u x)) M)
    (hp : 1 ≤ P) (hs : 0 ≤ S) (hm : 1 ≤ M) :
    Expressed μ (p+q) (fun x => atPower A (u x) *ᵥ f x)
      ((Fintype.card U:ℝ)+d) e ((p+1:ℝ)*(q+1)*(M*P')) (P*S*2) := by
  obtain ⟨V,J,_,_,B,v,g,hV,hJ,hv',hg,hb⟩ := h
  let C := ScaleModel.compose (pre A (leftProj U V)) (pre B (rightProj U V)) rfl
  refine ⟨U ⊕ V,J,inferInstance,inferInstance,C,fun x => together (u x) (v x),g,?_,hJ,
    fun x hx => together_unit (hu x hx) (hv' x hx),hg,?_⟩
  · simpa only [Fintype.card_sum,Nat.cast_add,add_le_add_iff_right] using
      add_le_add_right hV (Fintype.card U:ℝ)
  intro x hx
  have ht : Caps A (leftProj U V *ᵥ together (u x) (v x)) M (P*S) := by
    rw [leftProj_apply]
    exact (ha x hx).upgrade hp hs hm (hv x hx)
  have ht' : Caps B (rightProj U V *ᵥ together (u x) (v x)) P' (P*S) := by
    rw [rightProj_apply]
    exact (hb x hx).1.mono le_rfl hs (le_mul_of_one_le_left hs hp)
  refine ⟨(ht.pre (leftProj_op U V)).mul (ht'.pre (rightProj_op U V)) (by positivity) rfl, ?_⟩
  change atPower A (u x) *ᵥ f x = _
  unfold C
  rw [atPower_compose, atPower_pre, atPower_pre, leftProj_apply, rightProj_apply,
    (hb x hx).2, mulVec_mulVec]

end LogRank.ScaleModel
