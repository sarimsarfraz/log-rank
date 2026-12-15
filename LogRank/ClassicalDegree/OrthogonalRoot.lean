module
public import Mathlib.FieldTheory.Finite.Basic
public import LogRank.ClassicalDegree.Orthogonal
public import LogRank.ClassicalDegree.SquareDilation

/-!
# A root subgroup on a single hyperbolic pair

The quadratic form in these coordinates is a b + q(z).
The root is additive, injective for a nonzero direction, and
normalized by the determinant-one diagonal torus.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree.One
open Matrix QuadraticMap
open scoped Classical Matrix

variable {F : Type} [Field F] {t : ℕ}


abbrev Vec (t : ℕ) (F : Type) := Coord 1 t → F

def fst (x : Vec t F) := left x 0
def snd (x : Vec t F) := right x 0

def vec (a b : F) (z : Fin t → F) : Vec t F :=
  Sum.elim (Sum.elim (fun _ => a) (fun _ => b)) z

section
omit [Field F]

lemma fst_vec (a b : F) (z : Fin t → F) : fst (vec a b z) = a := rfl
lemma snd_vec (a b : F) (z : Fin t → F) : snd (vec a b z) = b := rfl
lemma tail_vec (a b : F) (z : Fin t → F) : tail (vec a b z) = z := rfl

lemma vec_ext {x y : Vec t F} (h : fst x = fst y) (k : snd x = snd y) (l : tail x = tail y) :
    x = y := by
  funext i
  rcases i with (i|i)|i
  · obtain rfl := Subsingleton.elim i (0 : Fin 1)
    exact h
  · obtain rfl := Subsingleton.elim i (0 : Fin 1)
    exact k
  exact congrFun l i

end

variable (q : QuadraticForm F (Fin t → F)) (w : Fin t → F)

abbrev O (q : QuadraticForm F (Fin t → F)) := orthogonal (Fin 1) q

lemma form (x : Vec t F) : quadratic q x = fst x * snd x + q (tail x) := by
  rw [quadratic,dotProduct,Fintype.sum_unique]
  rfl

def scalar (i : Fˣ) : SpecialLinearGroup (Coord 1 t) F :=
  ⟨diagonal (vec (i:F)⁻¹ i 1),by
    rw [det_diagonal,Fintype.prod_sum_type,Fintype.prod_sum_type,Fintype.prod_unique,
      Fintype.prod_unique]
    change (i:F)⁻¹ * i * (∏ _ : Fin t, (1:F)) = 1
    rw [Finset.prod_const_one,mul_one,inv_mul_cancel₀ i.ne_zero]⟩

lemma scalar_act (i : Fˣ) (x : Vec t F) :
    scalar (t := t) i • x = vec ((i:F)⁻¹ * fst x) (i * snd x) (tail x) := by
  change diagonal (vec (i:F)⁻¹ i 1) *ᵥ x = _
  apply vec_ext
  · exact mulVec_diagonal (vec (i:F)⁻¹ i 1) x (.inl (.inl 0))
  · exact mulVec_diagonal (vec (i:F)⁻¹ i 1) x (.inl (.inr 0))
  funext j
  change (diagonal _ *ᵥ x) (.inr j) = x (.inr j)
  rw [mulVec_diagonal]
  exact one_mul _

def torus (i : Fˣ) : O q :=
  ⟨scalar i,by
    intro x y
    dsimp only
    rw [form q,form q,scalar_act,fst_vec,snd_vec,tail_vec]
    have := i.ne_zero
    field_simp⟩

def root (s : F) : Module.End F (Vec t F) where
  toFun x := vec (fst x - s * q.polarBilin w (tail x) - s^2 * q w * snd x)
    (snd x) (tail x + (s * snd x) • w)
  map_add' x y := by
    have h : tail (x+y) = tail x + tail y := rfl
    have ha : fst (x+y) = fst x + fst y := rfl
    have hb : snd (x+y) = snd x + snd y := rfl
    rw [h,ha,hb,_root_.map_add,mul_add s (snd x),add_smul]
    apply vec_ext
    · change _ = (_ - _ - _ : F) + (_ - _ - _ : F)
      rw [fst_vec]
      ring
    · rfl
    change _ = (_ + _ : Fin t → F) + (_ + _ : Fin t → F)
    rw [tail_vec]
    abel
  map_smul' a x := by
    have h : tail (a • x) = a • tail x := rfl
    have ha : fst (a • x) = a * fst x := rfl
    have hb : snd (a • x) = a * snd x := rfl
    rw [h,ha,hb,_root_.map_smul,RingHom.id_apply,smul_eq_mul]
    apply vec_ext
    · change _ = a * (_ - _ - _ : F)
      rw [fst_vec]
      ring
    · rfl
    change _ = a • (_ + _ : Fin t → F)
    rw [tail_vec,smul_add,smul_smul,mul_left_comm]

lemma root_apply (s : F) (x : Vec t F) :
    root q w s x = vec (fst x - s * q.polarBilin w (tail x) - s^2 * q w * snd x)
      (snd x) (tail x + (s * snd x) • w) := rfl

lemma root_add (s r : F) : root q w (s+r) = root q w s ∘ₗ root q w r := by
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply,root_apply,fst_vec,snd_vec,tail_vec]
  apply vec_ext
  · rw [fst_vec,fst_vec,_root_.map_add,_root_.map_smul]
    change _ = _ - s * (_ + _ • polar q w w) - _
    rw [polar_self,two_nsmul,smul_eq_mul]
    ring
  · rfl
  rw [tail_vec,tail_vec,add_mul,add_smul,add_assoc,add_comm ((s * snd x) • w)]

lemma root_zero : root q w 0 = LinearMap.id := by
  apply LinearMap.ext
  intro x
  rw [LinearMap.id_apply,root_apply]
  apply vec_ext <;> simp [fst_vec,snd_vec,tail_vec]

lemma root_inj (hw : w ≠ 0) : Function.Injective (root q w) := by
  intro s r h
  have he := congrArg tail (LinearMap.congr_fun h (vec 0 1 0))
  simp only [root_apply,snd_vec,tail_vec,mul_one,zero_add] at he
  exact smul_left_injective F hw he

lemma root_scale (i : Fˣ) : ∀ (s : F) (x : Vec t F),
    root q w s (scalar (t := t) i • x) = scalar (t := t) i • root q w ((i:F)*s) x := by
  intro s x
  simp only [scalar_act,root_apply,fst_vec,snd_vec,tail_vec]
  apply vec_ext
  · rw [fst_vec,fst_vec]
    have := i.ne_zero
    field_simp
  · rfl
  rw [tail_vec,tail_vec,mul_assoc,mul_left_comm]

lemma root_preserve (s : F) (x : Vec t F) :
    quadratic q (root q w s x) = quadratic q x := by
  rw [form,form,root_apply,fst_vec,snd_vec,tail_vec,QuadraticMap.map_add q,q.map_smul,
    smul_eq_mul,polar_smul_right,smul_eq_mul,polar_comm q _ w,polarBilin_apply_apply]
  ring

variable [Finite F]

/-- An additive family of endomorphisms over the finite field has
determinant one. This avoids triangularity assumptions on the chosen basis. -/
lemma root_det (s : F) : LinearMap.det (root q w s) = 1 := by
  let _ := Fintype.ofFinite F
  have h (k : ℕ) : (LinearMap.det (root q w s))^k = LinearMap.det (root q w (k • s)) := by
    induction k with
    | zero => rw [pow_zero,zero_smul,root_zero,LinearMap.det_id]
    | succ k ih => rw [pow_succ,succ_nsmul,root_add,LinearMap.det_comp,ih]
  have hc : Fintype.card F • s = 0 := by
    rw [nsmul_eq_mul,FiniteField.cast_card_eq_zero,zero_mul]
  rw [← FiniteField.pow_card (LinearMap.det _),h,hc,root_zero,LinearMap.det_id]

def U (s : F) : O q :=
  ⟨⟨LinearMap.toMatrix' (root q w s),by rw [LinearMap.det_toMatrix',root_det]⟩,by
    intro x _
    change quadratic q (LinearMap.toMatrix' _ *ᵥ x) = quadratic q x
    rw [LinearMap.toMatrix'_mulVec,root_preserve]⟩

lemma U_apply (s : F) (x : Vec t F) : (U q w s).val • x = root q w s x :=
  LinearMap.toMatrix'_mulVec _ _

lemma U_add (s r : F) : U q w (s+r) = U q w s * U q w r := by
  apply Subtype.ext
  apply sl_ext
  intro x
  change (U q w (s+r)).val • x = ((U q w s).val * (U q w r).val) • x
  rw [mul_smul,U_apply,U_apply,U_apply,root_add,LinearMap.comp_apply]

lemma U_inj (hw : w ≠ 0) : Function.Injective (U q w) := by
  intro s r he
  apply root_inj q w hw
  apply LinearMap.ext
  intro x
  rw [← U_apply,← U_apply,he]

lemma U_torus (i : Fˣ) (s : F) : U q w s * torus q i = torus q i * U q w ((i:F)*s) := by
  apply Subtype.ext
  apply sl_ext
  intro x
  change ((U q w s).val * scalar i) • x = (scalar i * (U q w _).val) • x
  rw [mul_smul,mul_smul,U_apply,U_apply,root_scale]

end LogRank.ClassicalDegree.One
