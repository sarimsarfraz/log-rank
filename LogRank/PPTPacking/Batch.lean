module
public import LogRank.Queries
public import LogRank.Fourier

/-!
# A short nonadaptive parity tree from the number of distinct translates
-/

@[expose] public section
noncomputable section
namespace LogRank.PPT.Packing
open Matrix Finset Real
open scoped Classical Matrix ComplexConjugate

variable {G : Type} [AddCommGroup G]

/-- Enough inputs to make every selected character index pay a factor two. -/
def Many (B : Finset (AddChar G ℂ)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (_e : J → G), Fintype.card J = 2^B.card ∧
    ∀ i j, (∀ q ∈ B, q (_e i) = q (_e j)) → i = j

lemma Many.empty : Many (∅ : Finset (AddChar G ℂ)) :=
  ⟨Unit,inferInstance,fun _ => 0,by simp,fun _ _ _ => Subsingleton.elim _ _⟩

lemma Many.step [Fintype G] {B : Finset (AddChar G ℂ)} (h : Many B) (q : AddChar G ℂ)
    (d : G) (hd : ∀ s ∈ B, s d = 1) (hq : q d ≠ 1) : Many (insert q B) := by
  obtain ⟨J,hJ,e,he,h⟩ := h
  let a (i : J × Bool) := if i.2 then e i.1 + d else e i.1
  have hn : q ∉ B := fun h' => hq (hd _ h')
  refine ⟨J × Bool,inferInstance,a,?_,?_⟩
  · rw [Fintype.card_prod,Fintype.card_bool,he,card_insert_of_notMem hn,pow_succ]
  intro i j hij
  have h₁ : i.1 = j.1 := by
    apply h
    intro s hs
    have ha (k : J × Bool) : s (a k) = s (e k.1) := by
      unfold a
      split <;> simp [AddChar.map_add_eq_mul,hd _ hs]
    rw [← ha i,← ha j]
    exact hij s (mem_insert_of_mem hs)
  have h₂ := hij q (mem_insert_self _ _)
  rcases i with ⟨i,b⟩
  rcases j with ⟨j,c⟩
  change i = j at h₁
  subst j
  have hn' : q (e i) ≠ 0 := by
    intro hz
    simpa [hz] using AddChar.norm_apply q (e i)
  have hh : q (e i) * q d ≠ q (e i) := fun h' =>
    hq (mul_left_cancel₀ hn' (h'.trans (mul_one _).symm))
  cases b <;> cases c <;> simp [a,AddChar.map_add_eq_mul,hh,Ne.symm hh] at h₂ ⊢

variable [Fintype G]

lemma coeff_translate (f : G → Bool) (s : AddChar G ℂ) (x : G) :
    coeff (fun y => f (x+y)) s = coeff f s * s x := by
  refine coeff_of_expansion (fun y => f (x+y)) (fun q => coeff f q * q x) ?_ s
  intro y
  simp only [fourier_inversion_full f,AddChar.map_add_eq_mul,mul_assoc]

lemma Many.size (f : G → Bool) {B : Finset (AddChar G ℂ)} (h : Many B)
    (hs : B ⊆ support f) :
    2^B.card ≤ (univ.image (fun x y => f (x+y))).card := by
  obtain ⟨J,hJ,e,he,h⟩ := h
  let R := univ.image (fun x y => f (x+y))
  let row (i : J) : ↥R := ⟨fun y => f (e i + y),mem_image_of_mem _ (mem_univ _)⟩
  have hi : Function.Injective row := by
    intro i j hij
    apply h
    intro s hs'
    have h' : (fun y => f (e i + y)) = fun y => f (e j + y) := congrArg Subtype.val hij
    apply mul_left_cancel₀ (mem_support.mp (hs hs'))
    rw [← coeff_translate,← coeff_translate,h']
  rw [← he,← Fintype.card_coe]
  exact Fintype.card_le_of_injective row hi

lemma translated_patterns (f : G → Bool) :
    ∃ B ⊆ support f, 2^B.card ≤ (univ.image (fun x y => f (x+y))).card ∧
      ∀ x y, (∀ q ∈ B, q x = q y) → f x = f y := by
  let S := (support f).powerset.filter Many
  have he : (∅ : Finset (AddChar G ℂ)) ∈ S :=
    mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),Many.empty⟩
  obtain ⟨B,hB,hmax⟩ := exists_max_image S card ⟨_,he⟩
  obtain ⟨hsub,hm⟩ := mem_filter.mp hB
  have hs := mem_powerset.mp hsub
  refine ⟨B,hs,hm.size f hs,fun x y h => ?_⟩
  have hall (q : AddChar G ℂ) (hq : q ∈ support f) : q x = q y := by
    by_contra hn
    have hd (s) (hs' : s ∈ B) : s (x-y) = 1 := by
      rw [AddChar.map_sub_eq_div,h s hs',div_self]
      intro hz
      simpa [hz] using AddChar.norm_apply s y
    have hq' : q (x-y) ≠ 1 := by
      rw [AddChar.map_sub_eq_div]
      exact fun h' => hn (eq_of_div_eq_one h')
    have hi : insert q B ∈ S := mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hq hs),hm.step q (x-y) hd hq'⟩
    have hv := hmax _ hi
    rw [card_insert_of_notMem (fun hq'' => hn (h q hq''))] at hv
    omega
  apply sign_injective
  apply Complex.ofReal_injective
  rw [fourier_inversion,fourier_inversion]
  exact sum_congr rfl fun q hq => congrArg (coeff f q * ·) (hall q hq)

theorem translate_parity (hG : ∀ x : G, x+x=0) (f : G → Bool) :
    ∃ k : ℕ, ParityTree f k ∧ 2^k ≤ (univ.image (fun x y => f (x+y))).card := by
  obtain ⟨B,hB,hl,h⟩ := translated_patterns f
  have hq := Queries.of_fibers (Q:=fun q => q ∈ support f) (f:=f) (n:=0)
    B (fun _ hi => hB hi) (fun x => ⟨_,.leaf (f x) 0,fun y he =>
      h x y (fun q hq => (he q hq).symm)⟩)
  rw [zero_add] at hq
  exact ⟨B.card,hq.toParityTree hG,hl⟩

end LogRank.PPT.Packing
