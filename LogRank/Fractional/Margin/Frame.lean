module
public import LogRank.Fractional.Margin.Energy

/-!
# Restricting product functions to translated subgroups

A frame maps z to a ι(z) b with ι an injective homomorphism. Inside
a frame we may split into products g K x for fixed x and any left
coset representative g. The induction principle tracks the number
of remaining splits along every path.
-/
@[expose] public section
noncomputable section
namespace LogRank.Fractional
open Finset Margin
open scoped Classical RealInnerProductSpace

structure Frame (G L : Type) [Group G] [Group L] where
  map : L →* G
  inj : Function.Injective map
  a : G
  b : G

namespace Frame
variable {G L H U : Type} [Group G] [Group L] [Group H] [Group U]

def base (G : Type) [Group G] : Frame G G := ⟨MonoidHom.id G,Function.injective_id,1,1⟩

def row (C : Frame G L) (x : L) := C.a * C.map x
def col (C : Frame G L) (y : L) := C.map y * C.b
def eval (C : Frame G L) (z : L) := C.a * C.map z * C.b

@[simp] lemma eval_base (x : G) : (base G).eval x = x := by simp [base,eval]
lemma eval_mul (C : Frame G L) (x y : L) : C.eval (x*y) = C.row x * C.col y := by
  simp [eval,row,col,mul_assoc]

lemma injective (C : Frame G L) : Function.Injective C.eval :=
  fun _ _ h => C.inj (mul_left_cancel (mul_right_cancel h))

def sub (C : Frame G L) (K : Subgroup L) (g x : L) : Frame G K :=
  ⟨C.map.comp K.subtype,C.inj.comp Subtype.val_injective,C.a*C.map g,C.map x*C.b⟩

lemma eval_sub (C : Frame G L) (K : Subgroup L) (g x : L) (k : K) :
    (C.sub K g x).eval k = C.eval (g*k.val*x) := by simp [sub,eval,mul_assoc]

lemma col_sub (C : Frame G L) (K : Subgroup L) (g x : L) (k : K) :
    (C.sub K g x).col k = C.col (k.val*x) := by simp [sub,col,mul_assoc]

def Inside (C : Frame G L) (D : Frame G H) := ∀ x, ∃ y, C.eval x = D.eval y

lemma Inside.refl (C : Frame G L) : C.Inside C := fun x => ⟨x,rfl⟩

lemma Inside.base (C : Frame G L) : C.Inside (Frame.base G) := fun x => ⟨C.eval x,by simp⟩

lemma Inside.trans {C : Frame G L} {D : Frame G H} {E : Frame G U}
    (hc : C.Inside D) (hd : D.Inside E) : C.Inside E := by
  intro x
  obtain ⟨y,hy⟩ := hc x
  obtain ⟨z,hz⟩ := hd y
  exact ⟨z,hy.trans hz⟩

lemma sub_inside (C : Frame G L) (K : Subgroup L) (g x : L) :
    (C.sub K g x).Inside C := fun k => ⟨_,C.eval_sub K g x k⟩

def pull [Fintype L] (C : Frame G L) (T : Finset G) := univ.filter fun x => C.eval x ∈ T

@[simp] lemma mem_pull [Fintype L] (C : Frame G L) (T : Finset G) (x : L) :
    x ∈ C.pull T ↔ C.eval x ∈ T := by simp [pull]

@[simp] lemma base_pull [Fintype G] (T : Finset G) : (base G).pull T = T := by ext; simp

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {T : Finset G} {u v : G → V} {N δ τ : ℝ}

lemma gap [Fintype L] (C : Frame G L) (h : GroupGap T u v N δ) :
    GroupGap (C.pull T) (u ∘ C.row) (v ∘ C.col) N δ where
  pos := h.pos
  dpos := h.dpos
  one := h.one
  left x := h.left _
  right y := h.right _
  hit x y hxy := h.hit _ _ (by rwa [mem_pull,eval_mul] at hxy)
  miss x y hxy := h.miss _ _ (by rwa [mem_pull,eval_mul] at hxy)
  balance x y z := by
    simp only [Function.comp_apply,row,col,map_mul]
    rw [mul_assoc (C.map y),h.balance,← mul_assoc]
  invariant x y z := by
    simp only [Function.comp_apply,col,map_mul,mul_assoc]
    exact h.invariant _ _ _

/-- A statement parametrized by the local group, frame and number of
remaining splits. -/
abbrev Demand (G : Type) [Group G] :=
  ∀ {H : Type} [Group H] [Fintype H], Frame G H → ℕ → Prop

theorem descend [Fintype L] (C : Frame G L) (h : GroupGap T u v N δ)
    (ht : 0 < τ) (ht' : τ ≤ δ/4) (P : Demand G)
    (finish : ∀ {H : Type} [Group H] [Fintype H] (D : Frame G H),
      D.Inside C → Minority (D.pull T) τ → ∀ n, P D n)
    (next : ∀ {H : Type} [Group H] [Fintype H] (D : Frame G H),
      D.Inside C → ∀ (K : Subgroup H) (x : H), (K.index:ℝ) ≤ indexBound δ τ →
        ∀ n, (∀ g, P (D.sub K g x) n) → P D (n+1)) :
    P C (rounds δ) := by
  have haux (s : ℕ) : ∀ {H : Type} [Group H] [Fintype H] (D : Frame G H), D.Inside C →
      N < ‖avg (v ∘ D.col)‖^2 + (s:ℝ)*((δ/4)^2*N) → P D s := by
    induction s with
    | zero =>
      intro H _ _ D _ he
      rw [Nat.cast_zero,zero_mul,add_zero] at he
      exact (he.not_ge (avg_norm_sq _ (D.gap h).right)).elim
    | succ s ih =>
      intro H _ _ D hd he
      by_cases hm : Minority (D.pull T) τ
      · exact finish D hd hm _
      obtain ⟨K,x,hk,hx⟩ := (D.gap h).step ht ht' hm
      refine next D hd K x hk s (fun g => ih _ ((D.sub_inside K g x).trans hd) ?_)
      have hv : avg (v ∘ (D.sub K g x).col) = cosetMean (v ∘ D.col) K x := by
        simp only [cosetMean,Function.comp_def,col_sub]
      rw [hv]
      rw [Nat.cast_succ] at he
      linarith only [he,hx]
  refine haux _ C (.refl C) ?_
  have hs : 1 < (rounds δ:ℝ)*(δ/4)^2 := by linarith only [rounds_bound h.dpos]
  rw [← mul_assoc]
  exact (lt_mul_of_one_lt_left h.pos hs).trans_le (le_add_of_nonneg_left (sq_nonneg _))

end Frame
end LogRank.Fractional
