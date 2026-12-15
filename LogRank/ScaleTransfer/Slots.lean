module

public import LogRank.ScaleTransfer.Rounding

/-! Orthogonal projections on one factor of a dependent product. -/

@[expose] public section
noncomputable section
namespace LogRank.ScaleTransfer.Coord
open Entropy PowersEntropy SongZhang SongZhang.Gram CubeJets Matrix Finset Real
open scoped Classical Matrix ComplexOrder ComplexConjugate Kronecker


open Function

variable {J : Type} [Fintype J] {W : J → Type} [∀ j, Fintype (W j)] {i j : J}

def slotSwap (W : J → Type) (i : J) :
    ((∀ k, W k) × (∀ k, W k)) ≃ ((∀ k, W k) × (∀ k, W k)) where
  toFun p := (update p.1 i (p.2 i),update p.2 i (p.1 i))
  invFun p := (update p.1 i (p.2 i),update p.2 i (p.1 i))
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

def slotIndex (W : J → Type) (i : J) : ((∀ k, W k) × W i) ≃ ((∀ k, W k) × W i) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv := by rintro ⟨a,b⟩; simp
  right_inv := by rintro ⟨a,b⟩; simp

omit [∀ j, Fintype (W j)] in
lemma product_slot (v : ∀ k, W k → ℂ) (a : ∀ k, W k) (b : W i) :
    product v (update a i b) = v i b * ∏ k ∈ univ.erase i, v k (a k) := by
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i),update_self]
  congr 1
  exact prod_congr rfl fun k hk => by rw [update_of_ne (mem_erase.mp hk).1]

omit [∀ j, Fintype (W j)] in
lemma slot_invariant (v : ∀ k, W k → ℂ) (i : J) (a : (∀ k, W k) × (∀ k, W k)) :
    pair (product v) (product v) (slotSwap W i a) = pair (product v) (product v) a := by
  simp only [pair,slotSwap,Equiv.coe_fn_mk,product_slot]
  unfold product
  rw [← mul_prod_erase _ (fun k => v k (a.1 k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => v k (a.2 k)) (mem_univ i)]
  ring

def proj (i : J) (u : W i → ℂ) (x : (∀ k, W k) → ℂ) : (∀ k, W k) → ℂ :=
  fun a => u (a i) * ∑ b, star (u b) * x (update a i b)

variable {x y : (∀ k, W k) → ℂ} {u : W i → ℂ} {v : W j → ℂ}

omit [Fintype J] in
lemma proj_rel (x : (∀ k, W k) → ℂ) (i : J) (u : W i → ℂ) (a : ∀ k, W k) (b : W i) :
    u (a i) * proj i u x (update a i b) = u b * proj i u x a := by
  simp only [proj,update_self,update_idem]
  ring

omit [Fintype J] in
lemma proj_of_rel (hu : cnorm u = 1)
    (h : ∀ a b, u (a i) * x (update a i b) = u b * x a) : proj i u x = x := by
  funext a
  calc
    _ = ∑ b, star (u b) * (u b * x a) := by
      rw [proj,mul_sum]
      exact sum_congr rfl fun b _ => by rw [← h]; ring
    _ = (star u ⬝ᵥ u) * x a := by simp only [dotProduct,Pi.star_apply,sum_mul,mul_assoc]
    _ = _ := by rw [cnorm_star_mul,hu,one_pow,Complex.ofReal_one,one_mul]

omit [Fintype J] in
lemma proj_sub (i : J) (u : W i → ℂ) (x y : (∀ k, W k) → ℂ) :
    proj i u (x-y) = proj i u x - proj i u y := by
  funext a
  simp only [proj,Pi.sub_apply,mul_sub,sum_sub_distrib]

omit [Fintype J] in
lemma proj_comm (h : i ≠ j) (u : W i → ℂ) (v : W j → ℂ) (x : (∀ k, W k) → ℂ) :
    proj i u (proj j v x) = proj j v (proj i u x) := by
  funext a
  simp only [proj,update_of_ne h,update_of_ne h.symm,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [update_comm h]; ring

lemma proj_adj (x y : (∀ k, W k) → ℂ) (i : J) (u : W i → ℂ) :
    proj i u x ⬝ᵥ star y = x ⬝ᵥ star (proj i u y) := by
  let f : (∀ k, W k) × W i → ℂ := fun p =>
    x p.1 * (star (u (p.1 i)) * (u p.2 * star (y (update p.1 i p.2))))
  have he := (slotIndex W i).sum_comp f
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  simp only [f,slotIndex,Equiv.coe_fn_mk,update_self,update_idem,update_eq_self] at he
  simp only [proj,dotProduct,star_sum,Pi.star_apply,star_mul',star_star,mul_sum,sum_mul]
  refine Eq.trans ?_ he
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

lemma proj_le (hu : cnorm u = 1) (x : (∀ k, W k) → ℂ) : cnorm (proj i u x) ≤ cnorm x := by
  by_cases hz : cnorm (proj i u x) = 0
  · rw [hz]; exact cnorm_nn _
  have hp := (cnorm_nn _).lt_of_ne (Ne.symm hz)
  have h := cs x (star (proj i u x))
  have he := proj_adj x (proj i u x) i u
  rw [proj_of_rel hu (proj_rel x i u),cnorm_mul] at he
  rw [cnorm_star,← he] at h
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),sq] at h
  exact (mul_le_mul_iff_left₀ hp).mp h


variable {I : Type} [Fintype I] {w : I → ∀ k, W k → ℂ}
  {c : I → ℂ} {ε δ : ℝ}

theorem slot_approx
    (h : cnorm (mix c (fun i => pair (product (w i)) (product (w i))) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) (i : J) :
    ∃ u : W i → ℂ, cnorm u = 1 ∧ cnorm (x-proj i u x) ≤ 2 * δ := by
  obtain ⟨a,ha,hsa⟩ := good_row (slotSwap W i) (fun j => slot_invariant (w j) i) h hd
  let g : W i → ℂ := fun b => x (update a i b)
  have hg : 0 < cnorm g := by
    refine lt_of_lt_of_le ?_ (cnorm_coord g (a i))
    rw [show g (a i) = x a by simp [g]]
    exact norm_pos_iff.mpr ha
  let u := (cnorm g : ℂ)⁻¹ • g
  have hu : cnorm u = 1 := by
    rw [show u = (cnorm g : ℂ)⁻¹ • g from rfl,cnorm_smul,norm_inv,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos hg,inv_mul_cancel₀ hg.ne']
  let y := (x a)⁻¹ • row (pair x x ∘ slotSwap W i) a
  have hy : proj i u y = y := by
    apply proj_of_rel hu
    intro p b
    simp only [u,g,y,row,pair,slotSwap,Function.comp_apply,Equiv.coe_fn_mk,Pi.smul_apply,
      smul_eq_mul,update_self,update_idem]
    ring
  refine ⟨u,hu,(cnorm_triangle _ y _).trans ?_⟩
  rw [two_mul]
  refine add_le_add hsa ?_
  have hj := proj_le hu (x-y)
  rw [proj_sub,hy,cnorm_sub_comm] at hj
  exact hj.trans hsa

lemma project_all (u : ∀ i, W i → ℂ) (hu : ∀ i, cnorm (u i) = 1)
    (h : ∀ i, cnorm (x-proj i (u i) x) ≤ δ) (s : Finset J) :
    ∃ y, cnorm (x-y) ≤ (s.card:ℝ) * δ ∧ ∀ i ∈ s, proj i (u i) y = y := by
  induction s using Finset.induction_on with
  | empty => exact ⟨x,by simp [cnorm_zero],by simp⟩
  | @insert i s hi ih =>
    obtain ⟨y,hy,hs⟩ := ih
    refine ⟨proj i (u i) y,?_,?_⟩
    · rw [card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,add_mul,one_mul,add_comm]
      refine (cnorm_triangle _ (proj i (u i) x) _).trans (add_le_add (h i) ?_)
      rw [← proj_sub]
      exact (proj_le (hu i) _).trans hy
    intro j hj
    rcases mem_insert.mp hj with rfl|hj'
    · exact proj_of_rel (hu _) (proj_rel _ _ _)
    rw [proj_comm (show j ≠ i by rintro rfl; exact hi hj'),hs j hj']



omit [∀ j, Fintype (W j)] in
lemma product_of_rel (u : ∀ i, W i → ℂ)
    (h : ∀ i a b, u i (a i) * x (update a i b) = u i b * x a)
    (a b : ∀ k, W k) :
    product u a * x b = product u b * x a := by
  let m := fun (s : Finset J) (i : J) => if i ∈ s then b i else a i
  have hm : ∀ s : Finset J, (∏ i ∈ s, u i (a i)) * x (m s) =
      (∏ i ∈ s, u i (b i)) * x a := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp [m]
    | @insert i s hi ih =>
      have he : m (insert i s) = update (m s) i (b i) := by
        funext j
        by_cases hj : j = i
        · subst j; simp [m]
        simp [m,hj,update_of_ne]
      have hu := h i (m s) (b i)
      rw [show m s i = a i by simp [m,hi]] at hu
      rw [prod_insert hi,prod_insert hi,he,mul_assoc,mul_left_comm,hu,
        mul_left_comm (∏ j ∈ s, u j (a j)),ih,mul_assoc]
  simpa only [show m univ = b by simp [m],product] using hm univ

lemma projected_product (u : ∀ i, W i → ℂ) (hu : ∀ i, cnorm (u i) = 1)
    (h : ∀ i, proj i (u i) x = x) : ∃ r : ℂ, x = r • product u := by
  have hne : ∀ i, ∃ z, u i z ≠ 0 := by
    intro i
    by_contra! h0
    have hz : u i = 0 := funext h0
    have hh := hu i
    rw [hz,cnorm_zero] at hh
    exact zero_ne_one hh
  choose a ha using hne
  have hp : product u a ≠ 0 := prod_ne_zero_iff.mpr fun i _ => ha i
  refine ⟨x a / product u a,?_⟩
  funext b
  have hr : ∀ i p z, u i (p i) * x (update p i z) = u i z * x p := by
    intro i p z
    simpa only [h i] using proj_rel x i (u i) p z
  rw [Pi.smul_apply,smul_eq_mul,div_mul_eq_mul_div,eq_div_iff hp,mul_comm,
    product_of_rel u hr,mul_comm]

theorem product_approx
    (h : cnorm (mix c (fun i => pair (product (w i)) (product (w i))) - pair x x) ≤ ε)
    (hd : 2 * ε < cnorm x * δ) :
    ∃ u : ∀ i, W i → ℂ, ∃ r : ℂ, cnorm (x-r • product u) ≤ Fintype.card J * (2*δ) := by
  choose u hu hb using slot_approx h hd
  obtain ⟨y,hy,hfixed⟩ := project_all u hu hb univ
  obtain ⟨r,rfl⟩ := projected_product u hu fun i => hfixed i (mem_univ _)
  rw [card_univ] at hy
  exact ⟨u,r,hy⟩

end LogRank.ScaleTransfer.Coord
