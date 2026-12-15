module

public import LogRank.Interaction.Clifford.Frame

/-!
# Equivariant decompositions and their stabilizer representations

A system is a partition of the identity by pairwise orthogonal
projections transported by a finite group action. Empty pieces are
allowed. Each nonempty piece gives a unitary representation of the
stabilizer of its label.
-/
@[expose] public section
noncomputable section
namespace LogRank.Interaction.Clifford
open GroupEntropy Finset
open scoped Matrix ComplexConjugate Classical

variable {G B ι : Type} [Group G] [Fintype B]
  [Fintype ι] [DecidableEq ι]

def inertia (β : G →* Equiv.Perm B) (b : B) : Subgroup G where
  carrier := { g | β g b = b }
  one_mem' := by simp
  mul_mem' := by
    intro g k hg hk
    change β (g*k) b = b
    rw [map_mul,Equiv.Perm.mul_apply,show β k b = b from hk]
    exact hg
  inv_mem' := by
    intro g hg
    change β g⁻¹ b = b
    rw [map_inv]
    exact (congrArg (β g).symm (show β g b = b from hg).symm).trans
      ((β g).symm_apply_apply _)

omit [Fintype B] in
@[simp] theorem mem_inertia (β : G →* Equiv.Perm B) (b : B) (g : G) :
    g ∈ inertia β b ↔ β g b = b := Iff.rfl

structure System (U : URep G ι) (β : G →* Equiv.Perm B) where
  p : B → Matrix ι ι ℂ
  adjoint : ∀ b, (p b)ᴴ = p b
  idem : ∀ b, p b * p b = p b
  orthogonal : ∀ {a b}, a ≠ b → p a * p b = 0
  total : ∑ b, p b = 1
  move : ∀ g b, U.mat g * p b = p (β g b) * U.mat g

namespace System
variable {U : URep G ι} {β : G →* Equiv.Perm B} (S : System U β)

def labels : Finset B := univ.filter fun b => S.p b ≠ 0

@[simp] theorem mem_labels (b : B) : b ∈ S.labels ↔ S.p b ≠ 0 := by
  simp [labels]

def basis (b : B) : Frame (S.p b) := frame (S.adjoint b) (S.idem b)

def dim (b : B) : ℕ := (S.basis b).dim

@[simp] theorem trace (b : B) : (S.p b).trace = (S.dim b : ℂ) := (S.basis b).trace

theorem dim_pos {b : B} (hb : b ∈ S.labels) : 0 < S.dim b :=
  (S.basis b).dim_pos ((S.mem_labels b).mp hb)

theorem sum_labels : ∑ b ∈ S.labels, S.p b = 1 := by
  refine Eq.trans (sum_subset (subset_univ _) fun b _ hb => ?_) S.total
  exact by_contra fun h => hb ((S.mem_labels b).mpr h)

theorem sum_dim : ∑ b ∈ S.labels, S.dim b = Fintype.card ι := by
  apply Nat.cast_injective (R := ℂ)
  rw [Nat.cast_sum]
  simp only [← S.trace,← Matrix.trace_sum,S.sum_labels,Matrix.trace_one]

theorem card_le : S.labels.card ≤ Fintype.card ι := by
  rw [← S.sum_dim]
  simpa using sum_le_sum (s := S.labels) (f := fun _ => (1:ℕ)) (g := S.dim)
    (fun _ hb => S.dim_pos hb)

theorem nonempty [Nonempty ι] : S.labels.Nonempty :=
  card_pos.mp <| by
    by_contra! hn
    have he := S.sum_dim
    rw [card_eq_zero.mp (Nat.le_zero.mp hn),sum_empty] at he
    exact Fintype.card_ne_zero he.symm

theorem conjugate (g : G) (b : B) :
    U.mat g * S.p b * U.mat g⁻¹ = S.p (β g b) := by
  rw [S.move,Matrix.mul_assoc,← map_mul,mul_inv_cancel,map_one,Matrix.mul_one]

@[simp] theorem dim_move (g : G) (b : B) : S.dim (β g b) = S.dim b := by
  apply Nat.cast_injective (R := ℂ)
  rw [← S.trace,← S.trace,← S.conjugate,Matrix.trace_mul_cycle,← map_mul,
    inv_mul_cancel,map_one,Matrix.one_mul]

@[simp] theorem mem_labels_move (g : G) (b : B) : β g b ∈ S.labels ↔ b ∈ S.labels := by
  have h (k : G) (a : B) (ha : β k a ∈ S.labels) : a ∈ S.labels := by
    rw [mem_labels,← S.conjugate] at ha
    rw [mem_labels]
    exact fun he => ha (by rw [he,Matrix.mul_zero,Matrix.zero_mul])
  exact ⟨h g b, fun hb => h g⁻¹ _ (by rwa [← Equiv.Perm.mul_apply,← map_mul,inv_mul_cancel,map_one,Equiv.Perm.one_apply])⟩

theorem fixed (b : B) (g : G) (hg : g ∈ inertia β b) : U.mat g * S.p b = S.p b * U.mat g := by
  rw [S.move,(mem_inertia β _ _).mp hg]

def block (b : B) : URep (inertia β b) (Fin (S.dim b)) :=
  (S.basis b).compressed U _ (S.fixed b)

def partialChar (b : B) (g : G) : ℂ := (U.mat g * S.p b).trace

theorem sum_partialChar (g : G) : ∑ b, S.partialChar b g = U.chi g := by
  simp only [partialChar,← Matrix.trace_sum,← Matrix.mul_sum,S.total,Matrix.mul_one,URep.chi]

theorem sum_partialChar_labels (g : G) : ∑ b ∈ S.labels, S.partialChar b g = U.chi g := by
  simp only [partialChar,← Matrix.trace_sum,← Matrix.mul_sum,S.sum_labels,Matrix.mul_one,URep.chi]

theorem partialChar_zero {b : B} (hb : b ∉ S.labels) (g : G) : S.partialChar b g = 0 := by
  rw [mem_labels,not_not] at hb
  rw [partialChar,hb,Matrix.mul_zero,Matrix.trace_zero]

theorem block_char (b : B) (g : inertia β b) : (S.block b).chi g = S.partialChar b g :=
  (S.basis b).compressed_char U _ (S.fixed b) g

theorem partialChar_vanish {b : B} {g : G} (h : g ∉ inertia β b) : S.partialChar b g = 0 := by
  rw [mem_inertia] at h
  rw [partialChar,← S.idem,← Matrix.mul_assoc,S.move,Matrix.trace_mul_cycle,
    S.orthogonal (Ne.symm h),Matrix.zero_mul,Matrix.trace_zero]

theorem partialChar_conj (k : G) (b : B) (g : G) :
    S.partialChar (β k b) (k*g*k⁻¹) = S.partialChar b g := by
  rw [partialChar,partialChar,← S.conjugate,map_mul,map_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc (U.mat k⁻¹),← Matrix.mul_assoc (U.mat k⁻¹),← map_mul U.mat k⁻¹,inv_mul_cancel,
    map_one,Matrix.one_mul,← Matrix.mul_assoc,Matrix.trace_mul_cycle,← Matrix.mul_assoc,
    ← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]

theorem block_eigen {b : B} {g : inertia β b} {v : Fin (S.dim b) → ℂ} {z : ℂ}
    (hv : v ≠ 0) (he : (S.block b).mat g *ᵥ v = z • v) :
    ∃ w : ι → ℂ, w ≠ 0 ∧ U.mat (g:G) *ᵥ w = z • w :=
  (S.basis b).eigen U _ (S.fixed b) hv he

theorem block_scalar_of_scalar {b : B} {g : inertia β b} {z : ℂ}
    (he : U.mat (g:G) = z • (1 : Matrix ι ι ℂ)) :
    (S.block b).mat g = z • (1 : Matrix _ _ ℂ) :=
  (S.basis b).preserves_scalar U _ (S.fixed b) he

end System
end LogRank.Interaction.Clifford
