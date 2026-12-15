module
public import LogRank.MonoidRows.Strong
public import LogRank.MonoidRows.Local

/-!
# Duplicating a weak input

Condition on the other inputs and one output, then draw an independent
completion. Both uses of the duplicate, for symmetry and for support of
the matrix algebra, rely on the same exact conditional formula.
-/

@[expose] public section
noncomputable section
namespace LogRank.MonoidRows
open Heat Entropy Entropy.Law Finset Real Stretched
open scoped Classical

abbrev Pair (I G : Type) := (I → G) × (I → G)

variable {G I : Type} [Fintype G] [AddCommMonoid G] [Fintype I] [DecidableEq I]
  (η : Law G) (i j : I)

def mark (P : Prop) (x : ℝ) := if P then x else 0

def observed (t : Pair I G) := (view Prod.fst (univ.erase i) t,t.2 j)

def replica (t : Pair I G) := posterior (draw η I) (observed i j) t

def twins := (draw η I).joint (replica η i j)

def weakMass (t : Pair I G) := F η (Fintype.card I) (rest t.1 i) (t.2 j)

theorem E_twins (f : Pair I G × Pair I G → ℝ) :
    (twins η i j).E f = (draw η I).E (fun t => (replica η i j t).E fun s => f (t,s)) :=
  E_joint _ _ _

theorem twins_swap (P : Pair I G × Pair I G → Prop) :
    (twins η i j).prob (fun w => P (w.2,w.1)) = (twins η i j).prob P := by
  rw [prob_E,prob_E,E_twins,E_twins]
  exact Heat.E_swap _ (observed i j) (fun t s => if P (s,t) then 1 else 0)

theorem twins_first (P : Pair I G → Prop) :
    (twins η i j).prob (fun w => P w.1) = (draw η I).prob P := by
  rw [prob_E,prob_E,E_twins]
  exact (draw η I).E_congr fun t _ => E_const (replica η i j t) (if P t then 1 else 0)

theorem twins_second (P : Pair I G → Prop) :
    (twins η i j).prob (fun w => P w.2) = (draw η I).prob P :=
  (twins_swap η i j (fun w => P w.1)).trans (twins_first η i j P)

theorem twins_pos {t s : Pair I G} (h : 0 < twins η i j (t,s)) :
    0 < draw η I t ∧ 0 < draw η I s ∧ rest s.1 i = rest t.1 i ∧ s.2 j = t.2 j := by
  have ht := pos_of_mul_pos_left h ((replica η i j t).nn s)
  have hs := pos_of_mul_pos_right h ((draw η I).nn t)
  obtain ⟨hs,he⟩ := (posterior_pos_iff (draw η I) (observed i j) ht s).mp hs
  have hf := congrArg Prod.fst he
  exact ⟨ht,hs,sum_congr rfl (fun k hk => congrFun hf ⟨k,hk⟩),congrArg Prod.snd he⟩

theorem weakMass_eq {t s : Pair I G} (h : 0 < twins η i j (t,s)) :
    weakMass η i j s = weakMass η i j t := by
  obtain ⟨_,_,hr,ha⟩ := twins_pos η i j h
  rw [weakMass,weakMass,hr,ha]

theorem weakMass_iff {t : Pair I G} {K : ℝ} :
    K ^ (-(1/50:ℝ)) ≤ weakMass η i j t ↔ i ∉ J η K t.1 (t.2 j) := by
  rw [J,mem_filter,and_iff_right (mem_univ _),not_lt]
  rfl

theorem replica_integral (t : Pair I G) (f : G → ℝ) :
    (draw η I).E (fun s => mark (observed i j s = observed i j t) (f (s.1 i))) =
      (η.samples I).prob (fun y => view id (univ.erase i) y = view id (univ.erase i) t.1) *
      η.E (fun z => p η (Fintype.card I) (rest t.1 i + z) (t.2 j) * f z) := by
  let C := view (@id (I → G)) (univ.erase i)
  let a := t.2 j
  let g (x : I → G) (b : G) := mark ((C x,b) = (C t.1,a)) (f (x i))
  let V (x : I → G) := ∑ b, p η (Fintype.card I) (∑ k, x k) b * g x b
  change (draw η I).E (fun s => g s.1 (s.2 j)) = _
  rw [E_p η j g,← E_update η i V,prob_E,← E_mul_right]
  refine (η.samples I).E_congr fun y _ => ?_
  have hC (z : G) : C (Function.update y i z) = C y :=
    funext fun k => Function.update_of_ne (mem_erase.mp k.property).1 _ _
  by_cases h : C y = C t.1
  · have he : rest y i = rest t.1 i := sum_congr rfl fun k hk => congrFun h ⟨k,hk⟩
    rw [ite_eq_left h,one_mul]
    refine η.E_congr fun z _ => ?_
    simp only [V,g,mark,hC,h,Prod.mk.injEq,true_and,Function.update_self,mul_ite,mul_zero,
      sum_ite_eq',mem_univ,ite_true,sum_update,he,a]
  rw [ite_eq_right h,zero_mul]
  simp [V,g,mark,hC,h]

theorem replica_formula {t : Pair I G} (ht : 0 < draw η I t) (f : G → ℝ) :
    weakMass η i j t * (replica η i j t).E (fun s => f (s.1 i)) =
      η.E (fun z => p η (Fintype.card I) (rest t.1 i + z) (t.2 j) * f z) := by
  let C := fun y : I → G => view id (univ.erase i) y = view id (univ.erase i) t.1
  let E := fun s : Pair I G => observed i j s = observed i j t
  have hE : 0 < (draw η I).prob E := fiber_pos _ _ ht
  have he : (draw η I).prob E = (η.samples I).prob C * weakMass η i j t := by
    rw [prob_E]
    simpa only [mul_one,mark,weakMass,F,E,C] using replica_integral η i j t (fun _ => 1)
  have hC : 0 < (η.samples I).prob C := pos_of_mul_pos_left (he ▸ hE)
    (F_nn η _ _ _)
  rw [replica,posterior,E_condition _ _ hE]
  change weakMass η i j t * ((draw η I).E
    (fun s => mark (observed i j s = observed i j t) (f (s.1 i))) / (draw η I).prob E) = _
  rw [replica_integral η i j t f,he]
  have hf : 0 < weakMass η i j t := pos_of_mul_pos_right (he ▸ hE) hC.le
  change weakMass η i j t * ((η.samples I).prob C * _ / ((η.samples I).prob C * _)) = _
  field_simp

end LogRank.MonoidRows
