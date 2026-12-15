module
public import LogRank.Marton.Score
public import LogRank.Marton.Pair
public import LogRank.Marton.Submod

/-! A four-sample entropy and the two independent-fiber tests. -/
@[expose] public section
noncomputable section
namespace LogRank.Marton
open Entropy Entropy.Law Finset Real
open scoped Classical

open Heat

variable {G : Type} [AddCommGroup G] [Fintype G]

abbrev Grid (G : Type) := (G × G) × (G × G)

def quad (a b c e : Law G) : Law (Grid G) := (a.pair b).pair (c.pair e)

def row (t : G × G) := t.1 + t.2

def sums (t : Grid G) := (row t.1,row t.2)

def col (t : Grid G) := t.1.1 + t.2.1

def triple (t : Grid G) := (sums t,col t)

def mixed (a b c e : Law G) := ((quad a b c e).push triple).H

theorem condH_row (a b : Law G) :
    condH (a.pair b) row Prod.fst = a.H + b.H - (a ⊛ b).H := by
  have h : Function.Injective (fun t : G × G => (row t,t.1)) := by
    intro x y he
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj he
    unfold row at h₁
    rw [h₂] at h₁
    exact Prod.ext h₂ (add_left_cancel h₁)
  have he := chain (a.pair b) row Prod.fst
  rw [H_inj _ h,H_pair,show (a.pair b).push row = _ from pair_sum a b] at he
  linarith

theorem push_sums (a b c e : Law G) :
    (quad a b c e).push sums = (a ⊛ b).pair (c ⊛ e) := by
  unfold quad sums row
  rw [push_pair (a.pair b) (c.pair e) (fun t => t.1+t.2) (fun t => t.1+t.2),pair_sum,pair_sum]

theorem condH_col (a b c e : Law G) :
    condH (quad a b c e) sums col = mixed a b c e - (a ⊛ b).H - (c ⊛ e).H := by
  have h := chain (quad a b c e) sums col
  change mixed a b c e = _ at h
  rw [push_sums,H_pair] at h
  linarith

theorem condH_col_sum (a b c e : Law G) :
    (quad a b c e).E (fun t =>
      ((posterior (quad a b c e) sums t).push (fun s => s.1.1) ⊛
       (posterior (quad a b c e) sums t).push (fun s => s.2.1)).H) =
      condH (quad a b c e) sums col := by
  rw [condH_eq]
  refine (quad a b c e).E_congr fun t ht => ?_
  rw [show posterior (quad a b c e) sums t = _ from
    posterior_pair (a.pair b) (c.pair e) row row ht]
  rw [push_fst _ _ Prod.fst,push_snd _ _ Prod.fst]
  exact congrArg H (push_sum _ _ Prod.fst Prod.fst).symm

variable {p x y : Law G}

/-- The first coordinates in the two independent rows, each conditioned
on the sum of its row, give a competitor. -/
theorem Optimal.rows (ho : Optimal p x y) (b e : Law G) :
    10*d x y ≤ 10*(mixed x b y e -
      ((x ⊛ b).H + (y ⊛ e).H + x.H + y.H + b.H + e.H)/2) +
        ((x ⊛ b).H + (y ⊛ e).H - b.H - e.H)/2 := by
  have h := ho.test (quad x b y e) sums (fun t => t.1.1) (fun t => t.2.1)
  rw [condH_col_sum,condH_col,show condH (quad x b y e) sums (fun t => t.1.1) = _ from
    condH_fst (x.pair b) (y.pair e) row row Prod.fst,
    show condH (quad x b y e) sums (fun t => t.2.1) = _ from
      condH_snd (x.pair b) (y.pair e) row row Prod.fst,condH_row,condH_row,
    show (quad x b y e).push (fun t => t.1.1) = _ from
      push_fst (x.pair b) (y.pair e) Prod.fst,
    show (quad x b y e).push (fun t => t.2.1) = _ from
      push_snd (x.pair b) (y.pair e) Prod.fst,pair_fst,pair_fst,score] at h
  linarith

end LogRank.Marton
