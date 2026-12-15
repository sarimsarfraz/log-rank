module
public import LogRank.PrivateWalkSpec
public import LogRank.SpanWalk.Anchor

/-! A common protocol for all eligible subintervals. -/
@[expose] public section
noncomputable section
namespace LogRank.PrivateWalk
open Finset Ordered TwoThirds
open scoped Classical

variable {X Y Z I E : Type} {S A U : Finset X} {T B V : Finset Y}
  {a b c d k l m n p q r t D K : ℕ}


abbrev Request (m : ℕ) (Y : Type) := Y × Fin (m+1) × Fin (m+1)

variable [AddCommGroup E] {s : ℕ → X → Y → E} {w : Test E}

def answer (s : ℕ → X → Y → E) (m : ℕ) (x : X) (j : Request m Y) : E :=
  delta s j.2.1 j.2.2 x j.1

def eligible [Fintype Y] (w : Test E) (s : ℕ → X → Y → E) (m k : ℕ)
    (A : Finset X) : Finset (Request m Y) :=
  univ.filter fun j => j.2.1 ≤ j.2.2 ∧ Quiet w s k j.2.1 j.2.2 A {j.1}

def Lower [Fintype Y] (w : Test E) (s : ℕ → X → Y → E) (m k D : ℕ) : Prop :=
  ∀ A, BobOn (answer s m) A (eligible w s m k A) D

theorem single [Fintype Y] (hp : ∀ z, w 2 z ↔ z 0 ≠ z 1) (s : ℕ → X → Y → E)
    (m D : ℕ) : Lower w s m 2 D := by
  intro A
  refine ⟨_,.leaf (fun _ => 0) _,?_⟩
  rintro x hx ⟨y,i,j⟩ hj
  obtain ⟨hle,hq⟩ := (mem_filter.mp hj).2
  symm
  apply sub_eq_zero.mpr
  by_contra he
  have hl : i.val ≤ j.val := hle
  let τ : Times i j 2 := ![⟨i,mem_Icc.mpr ⟨le_rfl,hl⟩⟩,⟨j,mem_Icc.mpr ⟨hl,le_rfl⟩⟩]
  exact hq x hx y (mem_singleton_self _) ⟨τ,(hp _).mpr (Ne.symm he)⟩

lemma PrivateSteps.public_steps (hs : PrivateSteps s m c) : VectorSteps s m c :=
  fun i hi => BobProtocol.precomp hs id (fun y => (⟨i,hi⟩,y))

variable [Module ℝ E]

/-- A projected increment has one row expansion that works across every
column and every time, so the same expansion works for all intervals. -/
theorem PrivateSteps.factors (h : PrivateSteps s m c) (L : E →ₗ[ℝ] ℝ) :
    Factors (fun x (j : Request m Y) => L (answer s m x j)) (2^c) := by
  obtain ⟨I,iI,hi,A,B,he⟩ := (BobProtocol.map h (fun z _ => L z)).factors
  let b (i : I) (y : Y) (j : ℕ) := if hj : j < m then B i (⟨j,hj⟩,y) else 0
  let u (i : I) (y : Y) (j : ℕ) := ∑ a ∈ range j, b i y a
  have hp (x : X) (y : Y) (l : ℕ) (hl : l ≤ m) :
      L (s l x y) - L (s 0 x y) = ∑ i, A i x * u i y l := by
    rw [← sum_range_sub (fun a => L (s a x y))]
    simp only [u,mul_sum]
    rw [sum_comm (s := univ) (t := range l)]
    apply sum_congr rfl
    intro j hj
    have h' := (mem_range.mp hj).trans_le hl
    simpa only [map_sub,b,dite_eq_left h'] using he x (⟨j,h'⟩,y)
  refine ⟨I,iI,hi,A,fun i j => u i j.1 j.2.2 - u i j.1 j.2.1,?_⟩
  rintro x ⟨y,a,b⟩
  have ha := hp x y a (Nat.le_of_lt_succ a.isLt)
  have hb := hp x y b (Nat.le_of_lt_succ b.isLt)
  simp only [answer,delta,map_sub,mul_sub,sum_sub_distrib,← ha,← hb,sub_sub_sub_cancel_right]

lemma PrivateSteps.reversed (h : PrivateSteps s m c) (L : E →ₗ[ℝ] ℝ)
    (j : I → Request m Y) :
    Factors (fun i x => L (answer s m x (j i))) (2^c) := by
  obtain ⟨J,fJ,hc,A,B,he⟩ := h.factors L
  refine ⟨J,fJ,hc,fun a i => B a (j i),A,?_⟩
  intro i x
  simpa only [mul_comm] using he x (j i)

end LogRank.PrivateWalk
