module
public import LogRank.SimpleDegree.Exceptional.Ree.String
public import LogRank.SimpleDegree.Exceptional.Ree.Graph

/-! The fixed group contains the folded rank-one subgroups at the outer nodes. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [CharP F 2]


open Sparse

lemma checked_commute {P Q : Rows}
    (h : vanishes (prod P Q ++ prod Q P) = true) : Commute (eval F P) (eval F Q) := by
  simpa only [Commute,SemiconjBy,eval_prod] using checked_eq F h

lemma ends_commute {i j : R} (hi : i = 0 ∨ i = 4) (hj : j = 3 ∨ j = 7) (t u : F) :
    Commute (root i t) (root j u) := by
  have h (P Q : R → Rows) (hP : P = first ∨ P = second) (hQ : Q = first ∨ Q = second) :
      Commute (eval F (P i)) (eval F (Q j)) := by
    apply checked_commute
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      rcases hP with rfl | rfl <;> rcases hQ with rfl | rfl <;> decide
  apply Units.ext
  change Commute (step i t) (step j u)
  exact ((Commute.one_left _).add_left
    (((Commute.one_right _).add_right
      ((h first first (.inl rfl) (.inl rfl)).smul_right u)).add_right
      ((h first second (.inl rfl) (.inr rfl)).smul_right (u^2)) |>.smul_left t)).add_left
    (((Commute.one_right _).add_right
      ((h second first (.inr rfl) (.inl rfl)).smul_right u)).add_right
      ((h second second (.inr rfl) (.inr rfl)).smul_right (u^2)) |>.smul_left (t^2))

variable [Finite F] {m : ℕ} (hq : Nat.card F = 2^(2*m+1))

include hq in
lemma fold_mem {i : R} (hi : i = 0 ∨ i = 4) (t : F) :
    root i t * root (mate i) (twist m i t) ∈ largeReeGroup F m := by
  have hj : mate i = 3 ∨ mate i = 7 := by rcases hi with rfl | rfl <;> decide
  have he := (graph F m).mul_mem (pair_mem m i t) (graph_swap hq (pair_mem m i t))
  change (_,_) ∈ graph F m
  have hc := (ends_commute hi hj t (twist m i t)).eq
  simpa only [MonoidHom.id_apply,pair,Prod.swap_prod_mk,Prod.mk_mul_mk,← hc] using he

def upper (t : F) : largeReeGroup F m :=
  ⟨root 0 t * root 3 (twist m 0 t),fold_mem hq (.inl rfl) t⟩

def lower (t : F) : largeReeGroup F m :=
  ⟨root 4 t * root 7 (twist m 0 t),fold_mem hq (.inr rfl) t⟩

lemma upper_add (x y : F) : upper hq (x + y) = upper hq x * upper hq y := by
  apply Subtype.ext
  simp only [upper,Subgroup.coe_mul,root_add,map_add]
  exact (ends_commute (.inl rfl) (.inl rfl) y (twist m 0 x)).mul_mul_mul_comm _ _

lemma lower_add (x y : F) : lower hq (x + y) = lower hq x * lower hq y := by
  apply Subtype.ext
  simp only [lower,Subgroup.coe_mul,root_add,map_add]
  exact (ends_commute (.inr rfl) (.inr rfl) y (twist m 0 x)).mul_mul_mul_comm _ _

@[simp] lemma upper_zero : upper hq (0:F) = 1 := by
  apply Subtype.ext
  simp [upper]

@[simp] lemma lower_zero : lower hq (0:F) = 1 := by
  apply Subtype.ext
  simp [lower]

private lemma weave {G : Type} [Group G] {a b c d : G}
    (hbc : Commute b c) (hba : Commute b a) (hda : Commute d a) :
    a*b * (c*d) * (a*b) = (a*c*a) * (b*d*b) := by
  rw [hbc.mul_mul_mul_comm,(hba.mul_left hda).mul_mul_mul_comm]

lemma fold_rank_one {c : F} (hc : c ≠ 0) (t : F) :
    upper hq c * lower hq t * upper hq c =
      lower hq c⁻¹ * upper hq (c^2*t) * lower hq c⁻¹ := by
  apply Subtype.ext
  have ht := (map_ne_zero (twist m 0)).mpr hc
  simp only [upper,lower,Subgroup.coe_mul,map_inv₀,map_mul,map_pow]
  rw [weave (ends_commute (.inr rfl) (.inl rfl) _ _).symm
      (ends_commute (.inl rfl) (.inl rfl) _ _).symm
      (ends_commute (.inl rfl) (.inr rfl) _ _).symm,
    weave (ends_commute (.inl rfl) (.inr rfl) _ _).symm
      (ends_commute (.inr rfl) (.inr rfl) _ _).symm
      (ends_commute (.inr rfl) (.inl rfl) _ _).symm,
    rank_one .left hc,rank_one .right ht]

end LogRank.Exceptional.Ree
