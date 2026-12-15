module
public import LogRank.ClassicalDegree.OrthogonalRoot

/-!
# A Weyl element for a single orthogonal hyperbolic pair

Use three additive shifts to reverse the torus. This works over all
finite fields, including characteristic two.
-/

@[expose] public section
noncomputable section
namespace LogRank.ClassicalDegree.One
open Matrix QuadraticMap
open scoped Classical Matrix

variable {F : Type} [Field F] {t : ℕ}


def flip : Vec t F ≃ₗ[F] Vec t F where
  toFun x := vec (snd x) (fst x) (tail x)
  invFun x := vec (snd x) (fst x) (tail x)
  left_inv _ := vec_ext rfl rfl rfl
  right_inv _ := vec_ext rfl rfl rfl
  map_add' _ _ := vec_ext rfl rfl rfl
  map_smul' _ _ := vec_ext rfl rfl rfl

variable (q : QuadraticForm F (Fin t → F)) (w : Fin t → F)

def opposite : O q ≃* O q :=
  preservingEquiv (P := fun x _ => quadratic q x) (Q := fun x _ => quadratic q x) flip
    (by
      intro x _
      rw [form,form,mul_comm]
      rfl)

variable [Finite F]

def V (s : F) : O q := opposite q (U q w s)

lemma V_apply (s : F) (x : Vec t F) :
    (V q w s).val • x = vec (fst x) (snd x - s * q.polarBilin w (tail x) - s^2 * q w * fst x)
      (tail x + (s * fst x) • w) := by
  change transferSL flip (U q w s).val • x = _
  rw [transferSL_apply,U_apply,root_apply]
  rfl

def weyl : O q := U q w 1 * V q w (q w)⁻¹ * U q w 1

lemma weyl_components (hw : q w ≠ 0) (x : Vec t F) :
    fst ((weyl q w).val • x) = -q w * snd x ∧
    snd ((weyl q w).val • x) = -(q w)⁻¹ * fst x ∧
    tail ((weyl q w).val • x) = tail x + (-(q w)⁻¹ * q.polarBilin w (tail x)) • w := by
  have h (v : Vec t F) :
      (weyl q w).val • v =
        (U q w 1).val • ((V q w (q w)⁻¹).val • ((U q w 1).val • v)) := by
    change ((U q w 1).val * (V q w (q w)⁻¹).val * (U q w 1).val) • v = _
    rw [mul_smul,mul_smul]
  have hp : q.polarBilin w w = 2 * q w := by rw [polarBilin_apply_apply,polar_self,two_nsmul,two_mul]
  simp only [h,U_apply,root_apply,V_apply,fst_vec,snd_vec,tail_vec,_root_.map_add,_root_.map_smul,
    hp,smul_eq_mul,one_mul,one_pow]
  constructor
  · field_simp
    ring
  constructor
  · field_simp
    ring
  simp only [add_assoc,← add_smul]
  congr 2
  field_simp
  ring

lemma weyl_inverts (hw : q w ≠ 0) (i : Fˣ) :
    torus q i * weyl q w * torus q i = weyl q w := by
  apply Subtype.ext
  apply sl_ext
  intro x
  change (scalar i * (weyl q w).val * scalar i) • x = (weyl q w).val • x
  have h := i.ne_zero
  rw [mul_smul,mul_smul,scalar_act,scalar_act]
  apply vec_ext
  · rw [fst_vec,(weyl_components q w hw _).1,(weyl_components q w hw x).1,snd_vec]
    field_simp
  · rw [snd_vec,(weyl_components q w hw _).2.1,(weyl_components q w hw x).2.1,fst_vec]
    field_simp
  rw [tail_vec,(weyl_components q w hw _).2.2,(weyl_components q w hw x).2.2,tail_vec]

theorem order (ht : t ≤ 2) (hw : q w ≠ 0) :
    QuotientOrder (O q) 162 ∧ QuotientOrder (_root_.commutator (O q)) 162 := by
  have hw' : w ≠ 0 := fun h => hw (by rw [h,QuadraticMap.map_zero])
  have hc := (Nat.card_le_card_of_injective _ (O q).subtype_injective).trans SimpleDegree.sl_size
  have hm : Fintype.card (Coord 1 t) ≤ 4 := by
    simp only [Coord,Index,Fintype.card_sum,Fintype.card_fin]
    omega
  have he : Nat.card (O q) ≤ Nat.card F ^ 16 :=
    hc.trans (Nat.pow_le_pow_right Nat.card_pos (Nat.pow_le_pow_left hm 2))
  exact torus_order _ (U_add q w) (U_inj q w hw') _ (U_torus q w) _ (weyl_inverts q w hw) he

end LogRank.ClassicalDegree.One
