module

public import LogRank.MonoidRows.Tail
public import LogRank.Parent.Positions

/-!
# Hiding columns in a product table

Pad every column with independent samples. The empty space left by a
hidden input is discarded. Moving the hidden positions within columns
does not change the joint distribution of the original experiment and
the new total.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidRows.Parents
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

variable {G I Ω R : Type} [Fintype G] [Fintype Ω] [Fintype I] [DecidableEq I]
  [Fintype R] [DecidableEq R]

def boxes (η : Law G) (I R : Type) [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] :
    Law (R → I → G) := (η.samples I).samples R

def experiment (η : Law G) (μ : Law Ω) (I R : Type) [Fintype I] [DecidableEq I]
    [Fintype R] [DecidableEq R] : Law (Ω × (R → I → G)) :=
  μ.joint fun _ => boxes η I R

def hidden (X : Ω → I → G) (s : I → R) (e : Ω × (R → I → G)) :=
  Parent.hide s (X e.1) e.2

def pad (X : Ω → I → G) (s : I → R) (e : Ω × (R → I → G)) : R × I → G :=
  (Equiv.curry R I G).symm (hidden X s e)

variable {X Y : Ω → I → G} {η : Law G} {μ : Law Ω}

lemma prob_original (η : Law G) (μ : Law Ω) (I R : Type)
    [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R] (P : Ω → Prop) :
    (experiment η μ I R).prob (fun e => P e.1) = μ.prob P := by
  rw [prob_E, prob_E, experiment, E_joint]
  exact μ.E_congr fun x _ => E_const (boxes η I R) (if P x then 1 else 0)

lemma E_hidden (h : μ.push X = η.samples I) (s : I → R) (f : (R → I → G) → ℝ) :
    (experiment η μ I R).E (fun e => f (hidden X s e)) = (boxes η I R).E f := by
  rw [experiment, E_joint]
  unfold hidden
  rw [← μ.E_push X (fun x => (boxes η I R).E (fun T => f (Parent.hide s x T))), h]
  exact Parent.avg_hide η.isLaw s f

lemma push_pad (h : μ.push X = η.samples I) (s : I → R) :
    (experiment η μ I R).push (pad X s) = η.samples (R × I) := by
  apply ext_E
  intro f
  rw [E_push]
  let e := (Equiv.curry R I G).symm
  refine (E_hidden h s (fun T => f (e T))).trans ?_
  rw [E,E,← Equiv.sum_comp e]
  refine sum_congr rfl fun T _ => ?_
  rw [boxes,samples_apply,samples_apply,Fintype.prod_prod_type]
  simp only [samples_apply]
  rfl

omit [Fintype G] [Fintype Ω] [Fintype I] [DecidableEq I] [Fintype R] in
lemma pad_input (X : Ω → I → G) (s : I → R) (e : Ω × (R → I → G)) (i : I) :
    pad X s e (s i,i) = X e.1 i := by
  exact congrFun (Parent.read_hide s (X e.1) e.2) i

variable [AddCommMonoid G]

def total (T : R → I → G) : G := ∑ r, ∑ i, T r i

omit [Fintype G] [DecidableEq I] in
lemma total_hide (s : I → R) (x : I → G) (T : R → I → G) :
    total (Parent.hide s x T) = (∑ i, ∑ r ∈ univ.erase (s i), T r i) + ∑ i, x i := by
  rw [total,sum_comm,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_erase_add _ _ (mem_univ (s i))]
  apply congrArg₂ (· + ·)
  · exact sum_congr rfl fun r hr => ite_eq_right (mem_erase.mp hr).1
  simp [Parent.hide]

omit [Fintype G] [DecidableEq I] in
lemma total_hide_eq (s : I → R) (x y : I → G) (T : R → I → G)
    (h : ∑ i, x i = ∑ i, y i) : total (Parent.hide s x T) = total (Parent.hide s y T) := by
  rw [total_hide,total_hide,h]

omit [Fintype G] [Fintype Ω] [DecidableEq I] in
lemma pad_sum (X : Ω → I → G) (s : I → R) (e : Ω × (R → I → G)) :
    ∑ i, pad X s e i = total (hidden X s e) :=
  Fintype.sum_prod_type _

lemma pad_coupling (h : MonoidHeat.Coupling η μ X Y) (s : I → R) :
    MonoidHeat.Coupling η (experiment η μ I R) (pad X s) (pad Y s) := by
  refine ⟨push_pad h.left s, push_pad h.right s, ?_⟩
  intro e he
  have hx : 0 < μ e.1 := pos_of_mul_pos_left he ((boxes η I R).nn e.2)
  rw [pad_sum,pad_sum]
  exact total_hide_eq s _ _ _ (h.same e.1 hx)

omit [Fintype G] [DecidableEq I] in
lemma total_hide_move (s t : I → R) (x : I → G) (T : R → I → G) :
    total (Parent.hide s x (Parent.move s t T)) = total (Parent.hide t x T) := by
  rw [total,total,sum_comm,sum_comm (f := Parent.hide t x T)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp (Equiv.swap (s i) (t i)) (fun r => Parent.hide t x T r i)]
  refine sum_congr rfl fun r _ => ?_
  change (if r = s i then _ else _) = (if Equiv.swap _ _ _ = _ then _ else _)
  by_cases he : r = s i
  · subst r
    simp
  have hn : Equiv.swap (s i) (t i) r ≠ t i := fun h => he
    ((Equiv.swap (s i) (t i)).injective (h.trans (Equiv.swap_apply_left _ _).symm))
  rw [ite_eq_right he,ite_eq_right hn]
  rfl

lemma E_move (η : Law G) (μ : Law Ω) (X : Ω → I → G) (s t : I → R) (f : Ω → G → ℝ) :
    (experiment η μ I R).E (fun e => f e.1 (total (hidden X s e))) =
    (experiment η μ I R).E (fun e => f e.1 (total (hidden X t e))) := by
  rw [experiment, E_joint, E_joint]
  refine μ.E_congr fun x _ => ?_
  have h := Parent.avg_equiv (Parent.move s t) (Parent.tableLaw η)
    (fun T => f x (total (Parent.hide s (X x) T))) (Parent.tableLaw_move η s t)
  simp only [total_hide_move] at h
  exact h.symm

lemma prob_move (η : Law G) (μ : Law Ω) (X : Ω → I → G) (s t : I → R)
    (P : Ω → G → Prop) :
    (experiment η μ I R).prob (fun e => P e.1 (total (hidden X s e))) =
    (experiment η μ I R).prob (fun e => P e.1 (total (hidden X t e))) := by
  rw [prob_E,prob_E]
  exact E_move η μ X s t (fun x z => if P x z then 1 else 0)

omit [AddCommMonoid G] in
lemma prob_hidden (h : μ.push X = η.samples I) (s : I → R) (P : (R → I → G) → Prop) :
    (experiment η μ I R).prob (fun e => P (hidden X s e)) = (boxes η I R).prob P := by
  rw [prob_E,prob_E]
  exact E_hidden h s (fun T => if P T then 1 else 0)

end LogRank.MonoidRows.Parents
