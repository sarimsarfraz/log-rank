module
public import LogRank.MixedAnd.MixedInput.Rank
public import LogRank.MixedAnd.PrivateDegree.Sign
public import LogRank.TwoThirds.Abelian

/-!
# Mixed abelian and solvable group inputs

Fixed slices can use the two-thirds communication theorem. The
coordinates of the privately selected argument can depend arbitrarily
on both inputs. A common Fourier support removes their number from
the cost. In a full product, rank controls that common support.
-/

@[expose] public section
noncomputable section
namespace LogRank.MixedInput
open Finset PrivateDegree
open scoped Classical

variable {I X Y G : Type} [Fintype I] [DecidableEq I] [Fintype X] [Fintype Y]
  {T : I → Type} {a : X → Y → ∀ i, T i} {c d r : ℕ}

/-- A different group, function and pair of private maps can be used
at each public argument. The rank bound is for the full product. -/
def SolvableSlice (f : X → Y → Bool) (r : ℕ) :=
  ∃ (H : Type) (_ : Group H) (_ : Fintype H) (_ : Group.IsSolvable H)
    (g : H → Bool) (p : X → H) (q : Y → H),
    (productMatrix g).rank ≤ r ∧ ∀ x y, f x y = g (p x * q y)

omit [Fintype X] [Fintype Y] in
lemma SolvableSlice.protocol {f : X → Y → Bool} (h : SolvableSlice f r) :
    Protocol f ⌊twoThirdsCost r⌋₊ := by
  obtain ⟨H,_,_,_,g,p,q,hr,he⟩ := h
  obtain ⟨n,hn,hc⟩ := solvable_two_thirds H g
  rw [show f = fun x y => g (p x * q y) from funext fun x => funext (he x)]
  exact (hn.precomp p q).mono (Nat.le_floor (hc.trans (twoThirdsCost_mono hr)))

theorem varying_solvable {F : (∀ i, T i) → X → Y → Bool}
    (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hs : ∀ t, SolvableSlice (F t) r) (hd : ∀ x y, SignDegree (fun t => F t x y) d) :
    Protocol (fun x y => F (a x y) x y)
      (cost (d^2) ⌊twoThirdsCost r⌋₊ c (queryBits (Fintype.card I) c (d^2))) :=
  private_degree ha (fun t => (hs t).protocol) (fun x y => sign_degree_iff.mp (hd x y))

variable [AddCommGroup G] [Fintype G] {F : (∀ i, T i) → G → Bool}

def sliceCost (r : ℕ) := ⌊2*twoThirdsCost r⌋₊

omit [Fintype X] [Fintype Y] in
lemma abelian_slice (f : G → Bool) (p : X → G) (q : Y → G) (hr : sparsity f ≤ r) :
    Protocol (fun x y => f (p x + q y)) (sliceCost r) := by
  obtain ⟨k,_,_,h,hc⟩ := abelian_two_thirds G f
  rw [rank_identity] at hc
  exact (h.precomp p q).mono (Nat.le_floor (hc.trans
    (mul_le_mul_of_nonneg_left (twoThirdsCost_mono hr) (by norm_num))))

/-- Each fixed slice has sparsity at most r. Their supports need not
coincide. This includes the binary cube and unrestricted XOR inputs. -/
theorem mixed_addition (p : X → G) (q : Y → G)
    (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (hr : ∀ t, sparsity (F t) ≤ r) (hd : ∀ g, SignDegree (fun t => F t g) d) :
    Protocol (fun x y => F (a x y) (p x + q y))
      (cost (d^2) (sliceCost r) c (queryBits (Fintype.card I) c (d^2))) :=
  private_degree (F := fun t x y => F t (p x + q y)) ha
    (fun t => abelian_slice (F t) p q (hr t)) (fun x y => sign_degree_iff.mp (hd (p x + q y)))

/-- With common Fourier support there is no coordinate count in the cost. -/
theorem mixed_common (p : X → G) (q : Y → G)
    (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (S : Finset (AddChar G ℂ)) (hr : S.card ≤ r) (hs : ∀ t, support (F t) ⊆ S)
    (hd : ∀ g, SignDegree (fun t => F t g) d) :
    Protocol (fun x y => F (a x y) (p x + q y))
      (cost (d^2) (sliceCost r) c (spanBits r (d^2))) := by
  refine via_values (F := fun t x y => F t (p x + q y)) ha
    (fun t => abelian_slice (F t) p q ((card_le_card (hs t)).trans hr))
    (fun x y => (sign_degree_iff.mp (hd _)).sensitivity) fun B _ => ?_
  let H (t : ∀ i, B i) := F (fun i => (t i).val)
  exact span_reduction ((joint_le_support H p q S (fun _ => hs _)).trans hr) _

/-- Full independent group arguments and a surjective private argument.
The parameter is now the rank of the actual communication matrix. -/
theorem direct_product (ha : ∀ i, ValueProtocol (fun x y => a x y i) c)
    (honto : ∀ t, ∃ x y, a x y = t) (hd : ∀ g, SignDegree (fun t => F t g) d) :
    let r := (mixedMatrix F a).rank
    Protocol (fun (x : G × X) (y : G × Y) => F (a x.2 y.2) (x.1+y.1))
      (cost (d^2) (sliceCost r) c (spanBits r (d^2))) := by
  let S := univ.biUnion fun z : X × Y => support (F (a z.1 z.2))
  have hr : S.card ≤ (mixedMatrix F a).rank := by
    refine support_le_rank F a S fun s hs => ?_
    obtain ⟨z,_,hz⟩ := mem_biUnion.mp hs
    exact ⟨z.1,z.2,hz⟩
  refine mixed_common (F := F) (a := fun (x : G × X) (y : G × Y) => a x.2 y.2)
    Prod.fst Prod.fst (fun i => (ha i).precomp Prod.snd Prod.snd) S hr ?_ hd
  intro t s hs
  obtain ⟨x,y,rfl⟩ := honto t
  exact mem_biUnion.mpr ⟨(x,y),mem_univ _,hs⟩

end LogRank.MixedInput
