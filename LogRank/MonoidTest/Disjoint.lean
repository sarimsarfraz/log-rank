module

public import LogRank.MonoidTest.Probe

/-!
# Products on disjoint supports

Normalized convolution is matrix multiplication in each irreducible
coefficient space. When two signals are supported on disjoint positions,
their tests multiply exactly, using a single draw of the probes. The
convolution formula gives the same product in any other irreducible
factorization.
-/
@[expose] public section
noncomputable section
namespace LogRank.MonoidTest
open GroupEntropy Entropy Entropy.Law Finset
open scoped Classical ComplexConjugate InnerProductSpace Matrix

open CharacterMonoid
variable {G A : Type} [Group G] [Fintype G] [Fintype A] {P : Table G A}
  {x y z f h k l : G → ℂ}

variable {I : Type} [Fintype I] [DecidableEq I] {X : I → A} {J K : Finset I}

theorem part_pair (P : Table G A) (X : I → A) (hd : Disjoint J K) :
    part P X Jᶜ = part P X K * part P X (J ∪ K)ᶜ := by
  have h : Disjoint K (J ∪ K)ᶜ := disjoint_left.mpr fun i hi h =>
    (mem_compl.mp h) (mem_union_right _ hi)
  rw [← part_union h]
  congr 1
  ext i
  have hi : i ∈ J → i ∉ K := fun hi => disjoint_left.mp hd hi
  simp only [mem_union,mem_compl]
  tauto

theorem test_conv (hs : Simple P (part P X univ)) (hd : Disjoint J K)
    (hf : Supported P X J f) (hk : Supported P X K k) (ω : Noise I G) :
    test P X J ω f * test P X K ω k =
      test P X (J ∪ K) ω (conv (part P X univ) f k) := by
  obtain ⟨a,ha,rfl⟩ := hf
  obtain ⟨b,hb,rfl⟩ := hk
  have hx := hs.part J
  have hy := hs.part K
  have hz := hs.part (J ∪ K)ᶜ
  have hxy := hs.part (J ∪ K)
  rw [part_union hd] at hxy
  have hab := ha.mul hb hx hy hxy
  have htotal := hs
  rw [part_compl (J ∪ K),part_union hd] at htotal
  have hc :
      conv (part P X univ) (a * part P X Jᶜ) (b * part P X Kᶜ) =
        a*b * part P X (J ∪ K)ᶜ := by
    rw [part_compl (J ∪ K),part_union hd,part_pair P X hd,part_pair P X hd.symm,
      union_comm K J,← mul_assoc a,← mul_assoc b]
    exact conv_triple hx hy hz hxy htotal ha hb
  rw [hc,test_supported hs ha,test_supported hs hb]
  have hab' : Coeff (part P X (J ∪ K)) (a*b) := by rwa [part_union hd]
  rw [test_supported hs hab',probes_union hd,
    tensor_ip hx hy hxy (probes_coeff hx ω) ha (probes_coeff hy ω) hb]

theorem test_product (hs : Simple P (part P X univ)) (hd : Disjoint J K)
    (hx : Simple P x) (hy : Simple P y) (hz : Simple P z)
    (he : part P X univ = x*y*z) (hf : Coeff x f) (hk : Coeff y k)
    (hu : Supported P X J (f*y*z)) (hv : Supported P X K (k*x*z))
    (ω : Noise I G) :
    test P X J ω (f*y*z) * test P X K ω (k*x*z) =
      test P X (J ∪ K) ω (f*k*z) := by
  rw [test_conv hs hd hu hv,he]
  rw [he] at hs
  rw [conv_triple hx hy hz (hs.two hx hy hz) hs hf hk]

theorem test_key_product {X : I → Key P} {a b w : Key P}
    (hs : (∑ i, X i) ≠ Key.bad) (hd : Disjoint J K) (he : (∑ i, X i) = a+b+w)
    (hf : Coeff (charVal a) f) (hk : Coeff (charVal b) k)
    (hu : Supported P (row X) J (f*charVal (b+w)))
    (hv : Supported P (row X) K (k*charVal (a+w))) (ω : Noise I G) :
    test P (row X) J ω (f*charVal (b+w)) * test P (row X) K ω (k*charVal (a+w)) =
      test P (row X) (J ∪ K) ω (f*k*charVal w) := by
  have ht : a+b+w ≠ Key.bad := by rwa [← he]
  have ha : a+w ≠ Key.bad := valid_right (a := b) (by rwa [← add_assoc,add_comm b a])
  have hb : b+w ≠ Key.bad := valid_right (a := a) (by rwa [← add_assoc])
  have hq : part P (row X) univ = charVal a * charVal b * charVal w := by
    rw [row_total hs,he,charVal_add ht,charVal_add (valid_left ht)]
  rw [charVal_add hb,← mul_assoc] at hu
  rw [charVal_add ha,← mul_assoc] at hv
  rw [charVal_add hb,charVal_add ha,← mul_assoc f,← mul_assoc k]
  exact test_product (row_simple hs) hd (charVal_simple _) (charVal_simple _)
    (charVal_simple _) hq hf hk hu hv ω

omit [Fintype G] in
theorem shift_mul (g : G) (f h : G → ℂ) : shift g (f*h) = shift g f * shift g h := rfl

end LogRank.MonoidTest
