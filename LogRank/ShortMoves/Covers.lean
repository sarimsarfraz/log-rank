module
public import LogRank.ShortMoves.Peel
public import LogRank.ShortMoves.Certificate

/-! From a protocol on moves to a short two-sided rectangle cover on centers. -/
@[expose] public section
noncomputable section
namespace LogRank.ShortMoves
open Finset
open scoped Classical Pointwise


open Real

variable {X Y Z : Type} {d : ℕ}

/-- The leaf rectangles may overlap after projecting to the centers. -/
def Covered (f : X → Y → Z) (d : ℕ) : Prop :=
  ∃ (K : Type) (_ : Fintype K), Fintype.card K ≤ 2^d ∧
    ∃ (L : K → X → Prop) (R : K → Y → Prop) (v : K → Z),
      (∀ x y, ∃ k, L k x ∧ R k y) ∧ (∀ k x y, L k x → R k y → f x y = v k)

lemma leaves {f : X → Y → Z} (h : ValueProtocol f d) : Covered f d := by
  induction h with
  | leaf c n =>
    exact ⟨Unit,inferInstance,by simpa using Nat.one_le_pow n 2 (by decide),
      fun _ _ => True,fun _ _ => True,fun _ => c,fun x y => ⟨(),trivial,trivial⟩,
      fun _ _ _ _ _ => rfl⟩
  | alice q F n _ ih =>
    choose K hK hk L R v hh he using ih
    refine ⟨Σ b, K b,inferInstance,?_,fun k x => q x = k.1 ∧ L k.1 k.2 x,
      fun k => R k.1 k.2,fun k => v k.1 k.2,?_,?_⟩
    · rw [Fintype.card_sigma,Fintype.sum_bool,pow_succ,mul_two]
      exact Nat.add_le_add (hk _) (hk _)
    · intro x y
      obtain ⟨k,hl,hr⟩ := hh (q x) x y
      exact ⟨⟨q x,k⟩,⟨rfl,hl⟩,hr⟩
    intro k x y hl hr
    dsimp only
    rw [hl.1]
    exact he _ _ _ _ hl.2 hr
  | bob q F n _ ih =>
    choose K hK hk L R v hh he using ih
    refine ⟨Σ b, K b,inferInstance,?_,fun k => L k.1 k.2,
      fun k y => q y = k.1 ∧ R k.1 k.2 y,fun k => v k.1 k.2,?_,?_⟩
    · rw [Fintype.card_sigma,Fintype.sum_bool,pow_succ,mul_two]
      exact Nat.add_le_add (hk _) (hk _)
    · intro x y
      obtain ⟨k,hl,hr⟩ := hh (q y) x y
      exact ⟨⟨q y,k⟩,hl,⟨rfl,hr⟩⟩
    intro k x y hl hr
    dsimp only
    rw [hr.1]
    exact he _ _ _ _ hl hr.2

lemma density {a b u v : ℝ} (hb : 0 < b) (hu : 0 ≤ u) (hv : v ≤ b)
    (h : a*b ≤ exp d * (u*v)) : exp (-(d:ℝ))*a ≤ u := by
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)]
  apply le_of_mul_le_mul_right _ hb
  rw [mul_assoc]
  exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hu) (exp_pos _).le)

theorem Covered.boxes {f : X → Y → Z} (h : Covered f d) : Boxes f d := by
  obtain ⟨K,_,hk,L,R,v,hh,he⟩ := h
  intro S T hs ht
  let U k := S.filter (L k)
  let W k := T.filter (R k)
  let C k := U k ×ˢ W k
  have hc : S ×ˢ T ⊆ univ.biUnion C := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    obtain ⟨k,hl,hr⟩ := hh x y
    exact mem_biUnion.mpr ⟨k,mem_univ _,
      mem_product.mpr ⟨mem_filter.mpr ⟨hx,hl⟩,mem_filter.mpr ⟨hy,hr⟩⟩⟩
  obtain ⟨k₀,_⟩ := hh hs.choose ht.choose
  obtain ⟨k,_,hm⟩ := exists_max_image univ (fun k => (C k).card) ⟨k₀,mem_univ _⟩
  have hm' := ((card_le_card hc).trans card_biUnion_le).trans (sum_le_sum hm)
  unfold C at hm'
  rw [sum_const,card_univ,smul_eq_mul,card_product,card_product] at hm'
  have ha : (S.card:ℝ)*T.card ≤ exp d * ((U k).card*(W k).card) := by
    have hh' : (Fintype.card K:ℝ) ≤ (2:ℝ)^d := by exact_mod_cast hk
    have hp : (2:ℝ)^d ≤ exp d := by
      rw [← mul_one (d:ℝ),exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp 1]) _
    exact le_trans (by exact_mod_cast hm')
      (mul_le_mul_of_nonneg_right (hh'.trans hp) (by positivity))
  have hu : U k ⊆ S := filter_subset _ _
  have hw : W k ⊆ T := filter_subset _ _
  refine ⟨U k,hu,W k,hw,density (Nat.cast_pos.mpr (card_pos.mpr ht)) (by positivity)
    (Nat.cast_le.mpr (card_le_card hw)) ha,?_,v k,fun x hx y hy =>
      he k x y (mem_filter.mp hx).2 (mem_filter.mp hy).2⟩
  rw [mul_comm (S.card:ℝ),mul_comm ((U k).card:ℝ)] at ha
  exact density (Nat.cast_pos.mpr (card_pos.mpr hs)) (by positivity)
    (Nat.cast_le.mpr (card_le_card hu)) ha


variable {P Q : Type} {I : X → Type} {J : Y → Type}
  {f : P → Q → Bool} {a : X → P} {b : Y → Q} {m : ∀ x, I x → P} {n : ∀ y, J y → Q}

/-- The three witnesses use the same starting points and compatible endpoints.
Check those constraints locally on each side, keeping one bit for the output. -/
theorem project (h : Covered (difference f a b m n) d)
    (hr : Antichain f a m) (hc : Antichain (flip f) b n) :
    Covered (fun x y => f (a x) (b y)) (1+3*d) := by
  obtain ⟨K,_,hk,L,R,v,hh,he⟩ := h
  let D := Bool × K × K × K
  let valid (t : D) :=
    v t.2.1 = 2 * LogRank.sign t.1 ∨
    (v t.2.1 = -LogRank.sign t.1 ∧ v t.2.2.1 = LogRank.sign t.1 ∧ v t.2.2.2 = LogRank.sign t.1)
  let U (t : D) (x : X) := valid t ∧
    ∃ i i', L t.2.1 ⟨x,i⟩ ∧ L t.2.2.1 ⟨x,i'⟩ ∧ L t.2.2.2 ⟨x,i⟩
  let W (t : D) (y : Y) :=
    ∃ j j', R t.2.1 ⟨y,j⟩ ∧ R t.2.2.1 ⟨y,j⟩ ∧ R t.2.2.2 ⟨y,j'⟩
  refine ⟨D,inferInstance,?_,U,W,Prod.fst,?_,?_⟩
  · simp only [D,Fintype.card_prod,Fintype.card_bool]
    rw [pow_add,pow_one,mul_comm (3:ℕ),pow_mul,pow_succ,pow_two]
    exact Nat.mul_le_mul_left _ ((Nat.mul_le_mul hk (Nat.mul_le_mul hk hk)).trans_eq
      (mul_assoc _ _ _).symm)
  · intro x y
    rcases complete f a b m n hr hc x y with ⟨i,j,h⟩|⟨i,j,i',j',h₁,h₂,h₃⟩
    · obtain ⟨k,hl,hw⟩ := hh ⟨x,i⟩ ⟨y,j⟩
      exact ⟨⟨f (a x) (b y),k,k,k⟩,⟨Or.inl ((he _ _ _ hl hw).symm.trans h),
        i,i,hl,hl,hl⟩,j,j,hw,hw,hw⟩
    obtain ⟨k,hl,hw⟩ := hh ⟨x,i⟩ ⟨y,j⟩
    obtain ⟨l,hl',hw'⟩ := hh ⟨x,i'⟩ ⟨y,j⟩
    obtain ⟨r,hl'',hw''⟩ := hh ⟨x,i⟩ ⟨y,j'⟩
    exact ⟨⟨f (a x) (b y),k,l,r⟩,⟨Or.inr ⟨(he _ _ _ hl hw).symm.trans h₁,
      (he _ _ _ hl' hw').symm.trans h₂,(he _ _ _ hl'' hw'').symm.trans h₃⟩,
      i,i',hl,hl',hl''⟩,j,j',hw,hw',hw''⟩
  rintro t x y ⟨hv,i,i',hl,hl',hl''⟩ ⟨j,j',hw,hw',hw''⟩
  apply sound f a b m n x y t.1
  rcases hv with h|⟨h₁,h₂,h₃⟩
  · exact Or.inl ⟨i,j,(he _ _ _ hl hw).trans h⟩
  exact Or.inr ⟨i,j,i',j',(he _ _ _ hl hw).trans h₁,
    (he _ _ _ hl' hw').trans h₂,(he _ _ _ hl'' hw'').trans h₃⟩

end LogRank.ShortMoves
