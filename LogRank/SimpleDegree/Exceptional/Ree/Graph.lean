module
public import LogRank.SimpleDegree.Exceptional.Ree.Intertwining

/-! The generated subgroup of pairs is the graph of an involutory automorphism. -/
@[expose] public section
noncomputable section
namespace LogRank.Exceptional.Ree
open Finset
open scoped Classical Pointwise

open Subgroup Matrix
open scoped Matrix MatrixGroups

variable {F : Type} [Field F] [CharP F 2]


open Sparse

omit [CharP F 2] in
lemma map_eval (φ : F →+* F) (s : Rows) :
    φ.mapMatrix (eval F s) = eval F s := by
  induction s with
  | nil => simp
  | cons p s ih =>
    rw [eval_cons,map_add,ih,RingHom.mapMatrix_apply,Matrix.map_single,map_one]

omit [CharP F 2] in
lemma map_coeff (φ : F →+* F) (t : F) (s : Rows) :
    φ.mapMatrix (t • eval F s) = φ t • eval F s := by
  have he := map_eval φ s
  ext i j
  have h := congrArg (fun a : Mat F => a i j) he
  change φ (t * eval F s i j) = φ t * eval F s i j
  rw [map_mul]
  exact congrArg (φ t * ·) h

omit [CharP F 2] in
lemma map_step (φ : F →+* F) (i : R) (t : F) :
    φ.mapMatrix (step i t) = step i (φ t) := by
  rw [step,map_add,map_add,map_one,map_coeff,map_coeff,map_pow]
  rfl

lemma pair_inv (m : ℕ) (i : R) (t : F) : (pair m i t)⁻¹ = pair m i t := rfl

lemma pair_intertwines (m : ℕ) (i : R) (t : F) :
    Intertwines ((iterateFrobenius F 2 m).mapMatrix (pair m i t).1.val) (pair m i t).2.val := by
  rw [pair,root_val,map_step]
  exact step_intertwines i (iterateFrobenius F 2 m t)

variable {m : ℕ} {z : GL I F × GL I F}

lemma graph_intertwines (hz : z ∈ graph F m) :
    Intertwines ((iterateFrobenius F 2 m).mapMatrix z.1.val) z.2.val := by
  induction hz using Subgroup.closure_induction'' with
  | mem a ha =>
    obtain ⟨i,t,rfl⟩ := ha
    exact pair_intertwines m i t
  | inv_mem a ha =>
    obtain ⟨i,t,rfl⟩ := ha
    exact pair_intertwines m i t
  | one =>
    change Intertwines ((iterateFrobenius F 2 m).mapMatrix (1:Mat F)) 1
    rw [map_one]
    exact Intertwines.one
  | mul a b _ _ ih₁ ih₂ =>
    change Intertwines ((iterateFrobenius F 2 m).mapMatrix (a.1.val * b.1.val))
      (a.2.val * b.2.val)
    rw [map_mul]
    exact ih₁.mul ih₂

theorem graph_unique {a b c : GL I F} (hb : (a,b) ∈ graph F m)
    (hc : (a,c) ∈ graph F m) : b = c := by
  have h : (1,b * c⁻¹) ∈ graph F m := by
    simpa using (graph F m).mul_mem hb ((graph F m).inv_mem hc)
  have he := graph_intertwines h
  change Intertwines ((iterateFrobenius F 2 m).mapMatrix (1:Mat F)) (b*c⁻¹).val at he
  rw [map_one] at he
  exact mul_inv_eq_one.mp (Units.ext he.unique)

lemma graph_member (hz : z ∈ graph F m) : z.1 ∈ four F ∧ z.2 ∈ four F := by
  induction hz using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,t,rfl⟩ := ha
    exact ⟨root_mem i t, root_mem _ _⟩
  | one => exact ⟨(four F).one_mem,(four F).one_mem⟩
  | mul _ _ _ _ ha hb =>
    exact ⟨(four F).mul_mem ha.1 hb.1,(four F).mul_mem ha.2 hb.2⟩
  | inv _ _ ha => exact ⟨(four F).inv_mem ha.1,(four F).inv_mem ha.2⟩

lemma graph_total (m : ℕ) {a : GL I F} (ha : a ∈ four F) :
    ∃ b, (a,b) ∈ graph F m := by
  induction ha using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,t,rfl⟩ := ha
    exact ⟨_,pair_mem m i t⟩
  | one => exact ⟨1,(graph F m).one_mem⟩
  | mul _ _ _ _ ha hb =>
    obtain ⟨x,hx⟩ := ha
    obtain ⟨y,hy⟩ := hb
    exact ⟨x*y,(graph F m).mul_mem hx hy⟩
  | inv _ _ ha =>
    obtain ⟨x,hx⟩ := ha
    exact ⟨x⁻¹,(graph F m).inv_mem hx⟩


def lift (m : ℕ) (g : four F) : four F :=
  ⟨(graph_total m g.property).choose,
    (graph_member (graph_total m g.property).choose_spec).2⟩

lemma lift_mem (m : ℕ) (g : four F) : (g.val,(lift m g).val) ∈ graph F m :=
  (graph_total m g.property).choose_spec

lemma lift_eq {g h : four F} (hh : (g.val,h.val) ∈ graph F m) : lift m g = h :=
  Subtype.ext (graph_unique (lift_mem m g) hh)

lemma lift_mul (m : ℕ) (g h : four F) : lift m (g*h) = lift m g * lift m h :=
  lift_eq ((graph F m).mul_mem (lift_mem m g) (lift_mem m h))

variable [Finite F] (hq : Nat.card F = 2^(2*m+1))
include hq

lemma graph_swap (hz : z ∈ graph F m) : z.swap ∈ graph F m := by
  induction hz using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨i,t,rfl⟩ := ha
    have he : (pair m i t).swap = pair m (mate i) (twist m i t) := by
      simp [pair,twist_twist hq]
    rw [he]
    exact pair_mem _ _ _
  | one => exact (graph F m).one_mem
  | mul _ _ _ _ ha hb => exact (graph F m).mul_mem ha hb
  | inv _ _ ha => exact (graph F m).inv_mem ha

lemma lift_involutive : Function.Involutive (lift (F := F) m) :=
  fun g => lift_eq (graph_swap hq (lift_mem m g))

/-- The field twist together with the exchange of long and short roots. -/
def graphAut : MulAut (four F) where
  toFun := lift m
  invFun := lift m
  left_inv := lift_involutive hq
  right_inv := lift_involutive hq
  map_mul' := lift_mul m

theorem graphAut_root (i : R) (t : F) :
    graphAut hq ⟨root i t,root_mem i t⟩ =
      ⟨root (mate i) (twist m i t),root_mem _ _⟩ :=
  lift_eq (pair_mem m i t)

theorem graphAut_involutive : Function.Involutive (graphAut hq) :=
  lift_involutive hq

theorem fixed_iff (g : GL I F) :
    g ∈ largeReeGroup F m ↔ ∃ hg : g ∈ four F, graphAut hq ⟨g,hg⟩ = ⟨g,hg⟩ := by
  change (g,g) ∈ graph F m ↔ _
  constructor
  · intro h
    exact ⟨(graph_member h).1,lift_eq h⟩
  rintro ⟨hg,h⟩
  have he := lift_mem m ⟨g,hg⟩
  change lift m ⟨g,hg⟩ = ⟨g,hg⟩ at h
  rw [h] at he
  exact he

end LogRank.Exceptional.Ree

