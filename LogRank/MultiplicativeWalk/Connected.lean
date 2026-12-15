module

public import LogRank.MultiplicativeWalk.One

/-!
# A fourth-root protocol for connected inner-product families
-/

@[expose] public section
noncomputable section
namespace LogRank.MultiplicativeWalk
open Finset Module
open scoped Classical

variable {I X Y : Type}

variable {J : Type} {χ : I → X → Bool} {W : Submodule ℝ (X → ℝ)}
  {f : X → Y → Bool} {g : X → Bool} {A : Finset X} {m : ℕ}

def multiply (g : X → Bool) : (X → ℝ) →ₗ[ℝ] (X → ℝ) where
  toFun v x := v x * sign (g x)
  map_add' v w := by ext x; exact add_mul ..
  map_smul' r v := by ext x; exact mul_assoc ..

lemma bit (z : ZMod 2) : z = 0 ∨ z = 1 := by
  have h := z.val_lt
  have hz : z.val = 0 ∨ z.val = 1 := by omega
  rcases hz with hz|hz
  · exact Or.inl (ZMod.val_injective 2 (by simp [hz]))
  exact Or.inr (ZMod.val_injective 2 (hz.trans (by decide)))

lemma parity_add (x y z : Cube m) :
    sign (parity x (y+z)) = sign (parity x y) * sign (parity x z) := by
  simp only [parity,Pi.add_apply,mul_add,sum_add_distrib]
  generalize (∑ a, x a * y a) = b
  generalize (∑ a, x a * z a) = c
  rcases bit b with rfl|rfl <;> rcases bit c with rfl|rfl <;>
    simp [sign,show (1:ZMod 2) + 1 = 0 by decide]

/-- If the adjusted anchor is constant, connectivity suffices on each
row set even when the only nonconstant step occurs far along a path. -/
lemma connected_defend [Fintype X] {v : J → Cube m} {steps : I → Cube m}
    (h : Connected v steps) (u : X → Cube m) (p : Y → J) :
    ∃ q : X → Bool,
      Adaptive (fun i x => parity (u x) (steps i))
        (Adjust q (fun x y => parity (u x) (v (p y))))
        ((Submodule.span ℝ (Set.range (Matrix.of fun x j => sign (parity (u x) (v j))).col)).map
          (multiply q)) 1 := by
  obtain ⟨a,ha⟩ := h
  let q (x : X) := parity (u x) (v a)
  let M := Matrix.of fun x j => sign (parity (u x) (v j))
  let W := (Submodule.span ℝ (Set.range M.col)).map (multiply q)
  let F := Adjust q (fun x j => parity (u x) (v j))
  let χ (i : I) (x : X) := parity (u x) (steps i)
  have he (x j) : sign (F x j) = sign (parity (u x) (v j)) * sign (q x) := sign_twist ..
  have hf (j) : (fun x => sign (F x j)) ∈ W := by
    exact Submodule.mem_map.mpr ⟨M.col j,Submodule.subset_span ⟨j,rfl⟩,
      funext fun x => (he x j).symm⟩
  have edge (j j' i) (hj : v j' = v j + steps i) (x) :
      sign (F x j') = sign (F x j) * sign (χ i x) := by
    rw [he,he,hj,parity_add]
    unfold χ
    ring
  refine ⟨q,fun y => ?_⟩
  let g (x : X) := F x (p y)
  change Defend χ g 1 univ W
  refine defend_one ⟨_,hf (p y),fun _ _ => rfl⟩ ?_
  intro A _ hn
  let P (j : J) := ∀ r : ℝ, (∀ x ∈ A, sign (g x) = r * sign (F x j)) →
    ∃ i : I, ¬ Flat A (χ i) ∧ Fits A W (fun x => sign (g x) * sign (χ i x))
  have base : P a := by
    intro r hr
    have hfa : Flat A (fun x => F x a) := by
      refine ⟨true,fun x _ => sign_inj ?_⟩
      rw [he]
      exact sign_cancel (q x)
    exact (hn (flat_transfer hfa hr)).elim
  have step (j j' i) (hj : v j' = v j + steps i) (h : P j) : P j' := by
    intro r hr
    by_cases hs : Flat A (χ i)
    · obtain ⟨b,hb⟩ := hs
      apply h (r * sign b)
      intro x hx
      rw [hr x hx,edge _ _ _ hj,hb x hx]
      ring
    refine ⟨i,hs,_,W.smul_mem r (hf j),fun x hx => ?_⟩
    change r * sign (F x j) = sign (g x) * sign (χ i x)
    rw [hr x hx,edge _ _ _ hj,mul_assoc,mul_assoc,sign_cancel,mul_one]
  exact ha P base step (p y) 1 (fun x _ => (one_mul _).symm)

theorem connected_bound : ConnectedBound := by
  obtain ⟨C,hC,h⟩ := adaptive_one
  refine ⟨C,hC,?_⟩
  intro I X Y J _ _ _ _ m u v p steps d hd hv hp
  obtain ⟨q,hq⟩ := connected_defend hp u p
  rw [Matrix.rank_eq_finrank_span_cols] at hv
  obtain ⟨n,hn,hb⟩ := h _ _ _ d hd ((Submodule.finrank_map_le (multiply q) _).trans hv) hq
  have he := adjust_protocol q hn
  have hh : Adjust q (Adjust q (fun x y => parity (u x) (v (p y)))) =
      fun x y => parity (u x) (v (p y)) := by
    funext x y
    cases hx : q x <;> simp [Adjust,twist,hx]
  rw [hh] at he
  exact ⟨_,he,by push_cast; exact add_le_add_left hb _⟩

#print axioms connected_bound

end LogRank.MultiplicativeWalk
