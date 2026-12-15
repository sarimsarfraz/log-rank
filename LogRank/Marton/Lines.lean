module
public import LogRank.Marton.Four

/-! The three pairings of four draws and their common three-coordinate entropy. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

def flipGrid (t : Grid G) : Grid G := ((t.1.1,t.2.1),(t.1.2,t.2.2))

def diagonal (t : Grid G) : Grid G := ((t.1.1,t.2.2),(t.1.2,t.2.1))

def total (t : Grid G) := row t.1 + row t.2

def side (t : Grid G) := row t.1

def corner (t : Grid G) := t.1.2 + t.2.1

omit [AddCommGroup G] in
theorem quad_flip (a b c e : Law G) :
    (quad a b c e).push flipGrid = quad a c b e := by
  apply ext_E
  intro f
  simp only [quad,E_push,E_pair,flipGrid]
  exact a.E_congr fun _ _ => E_comm _ _ _

omit [AddCommGroup G] in
theorem quad_diag (a b c e : Law G) :
    (quad a b c e).push diagonal = quad a e b c := by
  apply ext_E
  intro f
  simp only [quad,E_push,E_pair,diagonal]
  refine a.E_congr fun i _ => ?_
  rw [E_comm e b]
  exact b.E_congr fun _ _ => E_comm _ _ _

omit [Fintype G] in
theorem total_flip (t : Grid G) : total (flipGrid t) = total t := by
  simp only [total,flipGrid,row]
  abel

omit [Fintype G] in
theorem total_diag (t : Grid G) : total (diagonal t) = total t := by
  simp only [total,diagonal,row]
  abel

omit [Fintype G] in
theorem corner_eq (hb : ∀ x : G, x+x = 0) (t : Grid G) :
    corner t = side t + col t := by
  unfold corner side row col
  rw [add_add_add_comm,hb,zero_add]

theorem push_side (a b c e : Law G) : (quad a b c e).push side = a ⊛ b :=
  (push_fst _ (c.pair e) row).trans (pair_sum a b)

theorem push_col (a b c e : Law G) : (quad a b c e).push col = a ⊛ c := by
  have h := push_side a c b e
  rw [← quad_flip a b c e,push_comp] at h
  exact h

theorem push_total (a b c e : Law G) :
    (quad a b c e).push total = (a ⊛ b) ⊛ (c ⊛ e) := by
  rw [← pair_sum,← push_sums,push_comp]
  rfl

omit [Fintype G] in
theorem sums_eq (x y : Grid G) :
    sums x = sums y ↔ total x = total y ∧ side x = side y := by
  simp only [sums,side,total,Prod.mk.injEq]
  constructor
  · rintro ⟨h,k⟩
    rw [h,k]
    exact ⟨rfl,rfl⟩
  · rintro ⟨h,k⟩
    rw [k] at h
    exact ⟨k,add_left_cancel h⟩

theorem H_total_side (a b c e : Law G) :
    ((quad a b c e).push (fun t => (total t,side t))).H =
      (a ⊛ b).H + (c ⊛ e).H := by
  rw [← H_pair,← push_sums]
  exact H_eq _ fun x y _ _ => by rw [sums_eq,Prod.mk.injEq]

theorem H_total_col (a b c e : Law G) :
    ((quad a b c e).push (fun t => (total t,col t))).H =
      (a ⊛ c).H + (b ⊛ e).H := by
  rw [← H_total_side,← quad_flip a b c e,push_comp]
  simp only [Function.comp_def,total_flip]
  rfl

theorem H_total_corner (a b c e : Law G) :
    ((quad a b c e).push (fun t => (total t,corner t))).H =
      (a ⊛ e).H + (b ⊛ c).H := by
  rw [← H_pair,← push_sums,← quad_diag a b c e,push_comp]
  refine H_eq _ fun x y _ _ => ?_
  simp only [Function.comp_apply,sums_eq,total_diag,Prod.mk.injEq]
  have hx : total x = side (diagonal x) + corner x := (total_diag x).symm
  have hy : total y = side (diagonal y) + corner y := (total_diag y).symm
  rw [hx,hy]
  constructor
  · rintro ⟨h,k⟩
    rw [k] at h
    exact ⟨by rw [k,h],add_right_cancel h⟩
  · rintro ⟨h,k⟩
    rw [k] at h
    exact ⟨by rw [k,h],add_left_cancel h⟩

omit [Fintype G] in
theorem triple_eq (x y : Grid G) :
    triple x = triple y ↔ (total x = total y ∧ side x = side y) ∧ col x = col y := by
  rw [triple,triple,Prod.mk.injEq,sums_eq]

theorem H_triple_side (hb : ∀ x : G, x+x = 0) (a b c e : Law G) :
    ((quad a b c e).push (fun t => ((total t,corner t),side t))).H = mixed a b c e := by
  refine H_eq _ fun x y _ _ => ?_
  simp only [triple_eq,Prod.mk.injEq,corner_eq hb]
  constructor
  · rintro ⟨⟨ht,h⟩,hs⟩
    rw [hs] at h
    exact ⟨⟨ht,hs⟩,add_left_cancel h⟩
  · rintro ⟨⟨ht,hs⟩,hc⟩
    exact ⟨⟨ht,by rw [hs,hc]⟩,hs⟩

theorem H_triple_col (hb : ∀ x : G, x+x = 0) (a b c e : Law G) :
    ((quad a b c e).push (fun t => ((total t,corner t),col t))).H = mixed a b c e := by
  refine H_eq _ fun x y _ _ => ?_
  simp only [triple_eq,Prod.mk.injEq,corner_eq hb]
  constructor
  · rintro ⟨⟨ht,h⟩,hc⟩
    rw [hc] at h
    exact ⟨⟨ht,add_right_cancel h⟩,hc⟩
  · rintro ⟨⟨ht,hs⟩,hc⟩
    exact ⟨⟨ht,by rw [hs,hc]⟩,hc⟩

theorem mixed_diag (hb : ∀ x : G, x+x = 0) (a b c e : Law G) :
    mixed a e b c = mixed a b c e := by
  rw [mixed,← quad_diag a b c e,push_comp,← H_triple_side hb]
  refine H_eq _ fun x y _ _ => ?_
  simp only [Function.comp_apply,triple_eq,total_diag,Prod.mk.injEq]
  change (total x = total y ∧ side (diagonal x) = side (diagonal y)) ∧ side x = side y ↔ _
  have hx : total x = side (diagonal x) + corner x := (total_diag x).symm
  have hy : total y = side (diagonal y) + corner y := (total_diag y).symm
  rw [and_congr_left_iff]
  intro _
  rw [and_congr_right_iff]
  intro he
  rw [hx,hy] at he
  constructor
  · intro h
    rw [h] at he
    exact add_left_cancel he
  · intro h
    rw [h] at he
    exact add_right_cancel he

end LogRank.Marton
