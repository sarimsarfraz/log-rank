module
public import LogRank.Ordered.Basic
public import LogRank.BobRank.Columns

/-!
# Bit protocols for public labels and local decoding
-/

@[expose] public section
noncomputable section
namespace LogRank.Ordered.Rank
open Finset Fractional
open scoped Classical Matrix

variable {X Y : Type} {f : X → Y → ℝ}
  {S U : Finset X} {T W : Finset Y} {a d r n : ℕ}


variable {k : ℕ}

lemma send_alice {Z : Type} (a : X → Fin k → Bool) (F : (Fin k → Bool) → X → Y → Z)
    (h : ∀ s, BobProtocol (F s) n) : BobProtocol (fun x y => F (a x) x y) (n + k) := by
  induction k with
  | zero =>
    have h0 : ∀ x, a x = (fun _ => false) := fun x => Subsingleton.elim _ _
    simp_rw [h0,Nat.add_zero]
    exact h _
  | succ k ih =>
    have hc (b : Bool) := ih (fun x => Fin.tail (a x)) (fun t => F (Fin.cons b t)) (fun t => h _)
    simpa only [Fin.cons_self_tail,Nat.add_succ] using
      BobProtocol.alice (fun x => a x 0) (fun b x y => F (Fin.cons b (Fin.tail (a x))) x y)
        (n + k) hc

lemma send_bob {Z : Type} (a : Y → Fin k → Bool) (F : (Fin k → Bool) → X → Y → Z)
    (h : ∀ s, BobProtocol (F s) n) : BobProtocol (fun x y => F (a y) x y) (n + k) := by
  induction k with
  | zero =>
    have h0 : ∀ y, a y = (fun _ => false) := fun y => Subsingleton.elim _ _
    simp_rw [h0,Nat.add_zero]
    exact h _
  | succ k ih =>
    have hc (b : Bool) := ih (fun y => Fin.tail (a y)) (fun t => F (Fin.cons b t)) (fun t => h _)
    simpa only [Fin.cons_self_tail,Nat.add_succ] using
      BobProtocol.bob (fun y => a y 0) (fun b x y => F (Fin.cons b (Fin.tail (a y))) x y)
        (n + k) hc

lemma alice {I Z : Type} [Fintype I] [Nonempty I] [DecidableEq I] {f : X → Y → Z}
    (i : X → I) (hI : Fintype.card I ≤ 2^k)
    (h : ∀ j, BobOn f (S.filter fun x => i x = j) T n) : BobOn f S T (n+k) := by
  choose g hg he using h
  have hc : Fintype.card I ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact hI
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨_,send_alice (e ∘ i) (fun s => g (Function.invFun e s)) (fun _ => hg _),?_⟩
  intro x hx y hy
  rw [Function.comp_apply,Function.leftInverse_invFun e.injective]
  exact he _ _ (mem_filter.mpr ⟨hx,rfl⟩) _ hy

lemma bob {I Z : Type} [Fintype I] [Nonempty I] [DecidableEq I] {f : X → Y → Z}
    (i : Y → I) (hI : Fintype.card I ≤ 2^k)
    (h : ∀ j, BobOn f S (T.filter fun y => i y = j) n) : BobOn f S T (n+k) := by
  choose g hg he using h
  have hc : Fintype.card I ≤ Fintype.card (Fin k → Bool) := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact hI
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc
  refine ⟨_,send_bob (e ∘ i) (fun s => g (Function.invFun e s)) (fun _ => hg _),?_⟩
  intro x hx y hy
  rw [Function.comp_apply,Function.leftInverse_invFun e.injective]
  exact he _ _ hx _ (mem_filter.mpr ⟨hy,rfl⟩)

lemma direct (hh : Hereditary f S T a) (hr : rk f S T ≤ r) : BobOn f S T (a*r) := by
  obtain ⟨I,_,q,hc,hq⟩ := row_codes hh hr
  by_cases hn : S.Nonempty
  · obtain ⟨x,hx⟩ := hn
    let _ : Nonempty I := ⟨q x⟩
    rw [← Nat.zero_add (a*r)]
    refine alice q hc (fun i => ?_)
    let V := S.filter fun x => q x = i
    by_cases hv : V.Nonempty
    · obtain ⟨u,hu⟩ := hv
      obtain ⟨hu,he⟩ := mem_filter.mp hu
      refine ⟨_,BobProtocol.leaf (f u) _,fun v hv => ?_⟩
      obtain ⟨hv,he'⟩ := mem_filter.mp hv
      exact hq _ hu _ hv (he.trans he'.symm)
    exact ⟨_,BobProtocol.leaf (fun _ => 0) _,fun v hv' => (hv ⟨v,hv'⟩).elim⟩
  exact ⟨_,BobProtocol.leaf (fun _ => 0) _,fun v hv => (hn ⟨v,hv⟩).elim⟩

/-- Exponent sufficient to bound both compressed sides by powers of two. -/
def size (a d : ℕ) := 2^(a+2*d+1)

lemma size_bounds (a d : ℕ) : a*2^d ≤ size a d ∧ (2*(a*2^d)+1)*2^d ≤ size a d := by
  have h : 0 < (2:ℕ)^d := by positivity
  have ha : a+1 ≤ 2^a := Nat.lt_two_pow_self
  have hp : 2*(a*2^d)+1 ≤ 2*2^a*2^d := by
    have hh := Nat.mul_le_mul_right (2^d) ha
    rw [Nat.add_mul,Nat.one_mul] at hh
    rw [Nat.mul_assoc]
    omega
  have hb : (2*(a*2^d)+1)*2^d ≤ size a d := by
    apply (Nat.mul_le_mul_right _ hp).trans_eq
    rw [size,pow_succ',pow_add,two_mul d,pow_add]
    ring
  exact ⟨(show a*2^d ≤ 2*(a*2^d)+1 by omega).trans
    ((Nat.le_mul_of_pos_right _ h).trans hb),hb⟩

theorem compress (hh : Hereditary f S T a) (hr : rk f S T ≤ 2^d) :
    ∃ U ⊆ S, ∃ W ⊆ T, U.card ≤ 2^(size a d) ∧ W.card ≤ 2^(size a d) ∧
      ∀ n, BobOn f U W n → BobOn f S T n := by
  obtain ⟨U,hu,hc,u,hu',he⟩ := compress_rows hh hr
  obtain ⟨W,hw,hd,v,g,hw',hf⟩ := compress_columns ((rk_mono hu Subset.rfl).trans hr)
  obtain ⟨h₁,h₂⟩ := size_bounds a d
  refine ⟨U,hu,W,hw,hc.trans (Nat.pow_le_pow_right (by decide) h₁),hd.trans ?_,fun n h => ?_⟩
  · let b := a*2^d
    have hp : U.card * U.card + 1 ≤ 2^(2*b+1) := by
      rw [pow_succ,two_mul,pow_add]
      have h' := Nat.mul_le_mul hc hc
      have h'' : 0 < (2:ℕ)^b * 2^b := by positivity
      change U.card * U.card ≤ 2^b * 2^b at h'
      omega
    exact (Nat.pow_le_pow_left hp _).trans
      ((pow_mul (2:ℕ) _ _).ge.trans (Nat.pow_le_pow_right (by decide) h₂))
  obtain ⟨F,hp,hF⟩ := h
  refine ⟨_,(hp.precomp u v).map g,fun x hx y hy => ?_⟩
  rw [hF _ (hu' x hx) _ (hw' y hy),hf _ (hu' x hx) _ hy,he _ hx _ hy]

end LogRank.Ordered.Rank
