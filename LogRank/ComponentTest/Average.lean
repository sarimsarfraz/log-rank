module

public import LogRank.ComponentTest.Triple

/-!
# Averaging group matrices over a normal subgroup
-/

@[expose] public section
noncomputable section
namespace LogRank.ComponentTest
open GroupEntropy Interaction.Tensor Interaction.Clifford Finset Subgroup
open scoped Classical Matrix ComplexConjugate commutatorElement

variable {G Q ι κ A : Type} [Group G] [Group Q]
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {φ : G →* Q} {K : Subgroup G} {L : Subgroup Q} {U : URep G ι} {V : URep G κ}

variable [Fintype G] [Fintype A]
    (P : Table K A) (U : URep G ι)

/-- Kernel-conjugacy average of a group matrix. -/
def avg (K : Subgroup G) (g : G) : Matrix ι ι ℂ :=
  (U.restrict K).averager (U.restrict K) (U.mat g)

lemma avg_inter (K : Subgroup G) (g : G) :
    avg U K g ∈ (U.restrict K).inter (U.restrict K) :=
  URep.averager_mem _ _ _

lemma avg_eq (K : Subgroup G) (g : G) :
    avg U K g = (Fintype.card K : ℂ)⁻¹ • ∑ k : K, U.mat ((k:G) * g * (k:G)⁻¹) := by
  simp only [avg,URep.averager_apply,URep.restrict_mat,Subgroup.coe_inv,map_mul]

lemma avg_adjoint (K : Subgroup G) (g : G) : (avg U K g)ᴴ = avg U K g⁻¹ := by
  rw [avg_eq,avg_eq,Matrix.conjTranspose_smul,Complex.star_def,map_inv₀,map_natCast,
    Matrix.conjTranspose_sum]
  congr 1
  exact sum_congr rfl fun k _ => by rw [← U.inv]; congr 1; group

lemma avg_move [K.Normal] (g s : G) :
    U.act U g (avg U K s) = avg U K (g*s*g⁻¹) := by
  rw [avg_eq,avg_eq,map_smul,map_sum]
  congr 1
  refine Fintype.sum_equiv (conjH K g).toEquiv _ _ fun k => ?_
  change _ = U.mat ((conjH K g k:G) * (g*s*g⁻¹) * ((conjH K g k:G))⁻¹)
  rw [URep.act_apply,← map_mul,← map_mul,conjH_apply]
  congr 1
  group

omit [Fintype ι] [DecidableEq ι] in
lemma class_character (a : A) (k x : K) :
    (Fintype.card K : ℂ)⁻¹ * ∑ t : K, P.chi a (t*k*t⁻¹*x) =
      (P.chi a k / (P.dim a : ℂ)) * P.chi a x := by
  have he := congrArg (fun M => (M * (P.rep a).mat x).trace) (P.averager_eq a ((P.rep a).mat k))
  rw [URep.averager_apply,Matrix.smul_mul,Matrix.sum_mul,Matrix.trace_smul,smul_eq_mul,
    Matrix.trace_sum,Matrix.smul_mul,Matrix.one_mul,Matrix.trace_smul,smul_eq_mul] at he
  simp only [← map_mul] at he
  exact he

lemma projection_translate (a : A) (k : K) :
    projection P U a * U.mat (k:G) =
      ((P.dim a:ℂ) / Fintype.card K) •
        ∑ x : K, P.chi a (k*x) • U.mat (x:G)⁻¹ := by
  rw [projection,Matrix.smul_mul,Matrix.sum_mul]
  congr 1
  symm
  refine Fintype.sum_equiv (Equiv.mulLeft k) _ _ fun x => ?_
  change _ = (P.chi a (k*x) • U.mat ((k*x:K):G)⁻¹) * U.mat (k:G)
  rw [Matrix.smul_mul,← map_mul,K.coe_mul,mul_inv_rev,mul_assoc,inv_mul_cancel,mul_one]

lemma projection_avg (a : A) (k : K) :
    projection P U a * avg U K k = (P.chi a k / (P.dim a:ℂ)) • projection P U a := by
  have he : avg U K k = (Fintype.card K : ℂ)⁻¹ • ∑ t : K, U.mat ((t*k*t⁻¹:K):G) := avg_eq _ _ _
  rw [he,Matrix.mul_smul,Matrix.mul_sum]
  simp only [projection_translate,← Finset.smul_sum]
  rw [sum_comm,projection,smul_comm (Fintype.card K:ℂ)⁻¹,smul_comm (P.chi a k / _)]
  congr 1
  rw [Finset.smul_sum,Finset.smul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_smul,smul_smul,smul_smul,class_character]

lemma projection_central (a : A) {M : Matrix ι ι ℂ}
    (hM : M ∈ (U.restrict K).inter (U.restrict K)) :
    projection P U a * M = M * projection P U a := by
  rw [projection,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [Matrix.smul_mul,Matrix.mul_smul]
  exact congrArg (P.chi a k • ·) ((URep.mem_inter_iff _ _ _).mp hM k⁻¹)

lemma projection_corner (a : A) {M : Matrix ι ι ℂ}
    (hM : M ∈ (U.restrict K).inter (U.restrict K))
    (hsp : M ∈ Submodule.span ℂ (Set.range (U.restrict K).mat)) :
    ∃ c : ℂ, projection P U a * M = c • projection P U a := by
  have hproj := ((U.restrict K).averager_proj (U.restrict K)).map_id M hM
  rw [← hproj]
  clear hM hproj
  induction hsp using Submodule.span_induction with
  | mem m hm =>
    obtain ⟨k,rfl⟩ := hm
    exact ⟨_,projection_avg P U a k⟩
  | zero => exact ⟨0,by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c,hc⟩ := hx
    obtain ⟨d,hd⟩ := hy
    exact ⟨c+d,by rw [map_add,Matrix.mul_add,hc,hd,add_smul]⟩
  | smul c x _ hx =>
    obtain ⟨d,hd⟩ := hx
    exact ⟨c*d,by rw [map_smul,Matrix.mul_smul,hd,smul_smul]⟩

end LogRank.ComponentTest
