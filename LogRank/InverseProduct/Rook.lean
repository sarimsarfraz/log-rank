module
public import LogRank.InverseProduct.RookModel

/-! Idempotents are identities on subsets. The maximal group is the full permutation group of the subset. -/
@[expose] public section
noncomputable section
namespace LogRank.InverseProduct.Rook
open Finset
open scoped Classical Pointwise


variable {X : Type}

lemma idem {e : Rook X} (he : e*e=e) {x y : X} (h : e.run x = some y) : x = y := by
  have hs := congrArg (fun t : Rook X => t.run x) he
  change (e*e).run x = e.run x at hs
  rw [run_mul,h] at hs
  exact injective h hs

lemma dichotomy {e : Rook X} (he : e*e=e) (x : X) :
    e.run x = none ∨ e.run x = some x := by
  cases h : e.run x with
  | none => exact Or.inl rfl
  | some y => exact Or.inr (congrArg some (idem he h).symm)

instance : IsInverse (Rook X) where
  regular p := by
    refine Rook.ext fun x => ?_
    rw [run_mul]
    cases h : p.run x with
    | none => rfl
    | some y =>
      have he := (star_run p y x).mpr h
      simp only [Option.bind_some,run_mul,he,h]
  fixed e he := by
    refine Rook.ext fun x => ?_
    apply by_some
    intro y
    rw [star_run]
    constructor
    · intro h
      cases idem he h
      exact h
    · intro h
      cases idem he h
      exact h
  commute e d he hd := by
    refine Rook.ext fun x => ?_
    rw [run_mul,run_mul]
    rcases dichotomy he x with hx|hx <;> rcases dichotomy hd x with hy|hy <;>
      simp [hx,hy]

def Dom (e : Idem (Rook X)) := {x : X // e.val.run x = some x}

variable {e : Idem (Rook X)}

instance [Fintype X] : Fintype (Dom e) := Fintype.ofInjective _ Subtype.val_injective

lemma on_dom (g : MaxGroup e) {x y : X} (h : g.val.run x = some y) :
    e.val.run x = some x ∧ e.val.run y = some y := by
  have hs := (star_run g.val y x).mpr h
  constructor
  · rw [← g.src,run_mul,h]
    exact hs
  rw [← g.dst,run_mul,hs]
  exact h

lemma image_exists (g : MaxGroup e) (x : Dom e) :
    ∃ y : Dom e, g.val.run x.val = some y.val := by
  cases h : g.val.run x.val with
  | some y => exact ⟨⟨y,(on_dom g h).2⟩,rfl⟩
  | none =>
    have he := (congrArg (fun q : Rook X => q.run x.val) g.src).trans x.property
    change (star g.val*g.val).run x.val = _ at he
    rw [run_mul,h] at he
    contradiction

def act (g : MaxGroup e) (x : Dom e) := (image_exists g x).choose

lemma run_act (g : MaxGroup e) (x : Dom e) :
    g.val.run x.val = some (act g x).val := (image_exists g x).choose_spec

lemma act_inv (g : MaxGroup e) (x : Dom e) : act g⁻¹ (act g x) = x :=
  Subtype.ext (Option.some.inj ((run_act g⁻¹ _).symm.trans
    ((star_run g.val _ _).mpr (run_act g x))))

def perm (g : MaxGroup e) : Equiv.Perm (Dom e) where
  toFun := act g
  invFun := act g⁻¹
  left_inv := act_inv g
  right_inv x := by simpa only [inv_inv] using act_inv g⁻¹ x

theorem perm_injective (e : Idem (Rook X)) : Function.Injective (perm (e := e)) := by
  intro g h he
  apply MaxGroup.ext
  refine Rook.ext fun x => ?_
  by_cases hx : e.val.run x = some x
  · let t : Dom e := ⟨x,hx⟩
    exact (run_act g t).trans ((congrArg (fun p : Equiv.Perm (Dom e) => some (p t).val) he).trans
      (run_act h t).symm)
  apply by_some
  intro y
  exact iff_of_false (fun hy => hx (on_dom g hy).1) (fun hy => hx (on_dom h hy).1)

def extend (p : Equiv.Perm (Dom e)) (x : X) : Option X :=
  if h : e.val.run x = some x then some (p ⟨x,h⟩).val else none

lemma extend_eq (p : Equiv.Perm (Dom e)) (x : Dom e) :
    extend p x.val = some (p x).val := by
  obtain ⟨x,hx⟩ := x
  exact dite_eq_left hx

lemma extend_some (p : Equiv.Perm (Dom e)) (x y : X) :
    extend p x = some y → ∃ t : Dom e, x = t.val ∧ y = (p t).val := by
  unfold extend
  split
  next h =>
    intro he
    exact ⟨⟨x,h⟩,rfl,(Option.some.inj he).symm⟩
  simp

def ofPerm (p : Equiv.Perm (Dom e)) : Rook X where
  run := extend p
  back := extend p.symm
  graph x y := by
    constructor
    · intro h
      obtain ⟨t,rfl,rfl⟩ := extend_some p x y h
      rw [extend_eq,p.symm_apply_apply]
    intro h
    obtain ⟨t,rfl,rfl⟩ := extend_some p.symm y x h
    rw [extend_eq,p.apply_symm_apply]

lemma ofPerm_id (p : Equiv.Perm (Dom e)) : ofPerm p.symm * ofPerm p = e.val := by
  refine Rook.ext fun x => ?_
  change (extend p x).bind (extend p.symm) = _
  rcases dichotomy e.sq x with hx|hx
  · simp [extend,hx]
  let t : Dom e := ⟨x,hx⟩
  rw [hx]
  change (extend p t.val).bind (extend p.symm) = some t.val
  rw [extend_eq,Option.bind_some,extend_eq,p.symm_apply_apply]

def liftPerm (p : Equiv.Perm (Dom e)) : MaxGroup e :=
  ⟨ofPerm p,ofPerm_id p,ofPerm_id p.symm⟩

@[simp] lemma perm_lift (p : Equiv.Perm (Dom e)) : perm (liftPerm p) = p := by
  ext x
  exact Subtype.ext (Option.some.inj ((run_act (liftPerm p) x).symm.trans
    (extend_eq p x)))

def symmetric (e : Idem (Rook X)) : MaxGroup e ≃* Equiv.Perm (Dom e) where
  toFun := perm
  invFun := liftPerm
  left_inv x := perm_injective e (perm_lift (perm x))
  right_inv := perm_lift
  map_mul' g h := by
    ext x
    have hh := run_act (g*h) x
    rw [MaxGroup.mul_val,run_mul,run_act,Option.bind_some,run_act] at hh
    exact Subtype.ext (Option.some.inj hh.symm)

end LogRank.InverseProduct.Rook
