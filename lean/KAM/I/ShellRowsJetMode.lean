import KAM.I.JetTriangular
import KAM.I.FormalLabels

/-! Finite sequence convolution in the Laurent algebra. -/
noncomputable section
namespace KAM.I.Shell.Temporal
open Coeff (Jet)
open Coeff.Laurent
open Strip (Seq spike conv)
open KAM.I.Jet (Coeffs FiniteModes)

variable {f g : Strip.Seq}

open Classical in
def encode (f : Strip.Seq) : Modes ℂ :=
  if h : FiniteModes f then ∑ k ∈ h.choose, AddMonoidAlgebra.single k (f k) else 0

theorem encode_coeff (hf : FiniteModes f) (k : ℤ) :
    (encode f).coeff k = f k := by
  classical
  rw [encode,dif_pos hf]
  have h : (∑ i ∈ hf.choose, AddMonoidAlgebra.single i (f i) : Modes ℂ).coeff k =
      ∑ i ∈ hf.choose, (AddMonoidAlgebra.single i (f i) : Modes ℂ).coeff k := by
    induction hf.choose using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih => rw [Finset.sum_insert hi,Finset.sum_insert hi,
        AddMonoidAlgebra.coeff_add,Finsupp.add_apply,ih]
  rw [h]
  simp only [AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  by_cases hk : k ∈ hf.choose
  · simp [hk]
  · simp [hk,hf.choose_spec k hk]

theorem encode_mul (hf : FiniteModes f) (hg : FiniteModes g) :
    encode (conv f g) = encode f * encode g := by
  classical
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rw [encode_coeff (hf.mul hg), AddMonoidAlgebra.coeff_mul_apply_left]
  change (∑' i : ℤ, f i * g (k-i)) = ∑ i ∈ (encode f).coeff.support,
    (encode f).coeff i * (encode g).coeff (-i+k)
  rw [tsum_eq_sum (s := (encode f).coeff.support)]
  · apply Finset.sum_congr rfl
    intro i _
    rw [encode_coeff hf,encode_coeff hg,sub_eq_neg_add]
  · intro i hi
    rw [Finsupp.notMem_support_iff,encode_coeff hf] at hi
    rw [hi,zero_mul]

theorem encode_add (hf : FiniteModes f) (hg : FiniteModes g) :
    encode (f+g) = encode f + encode g := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rw [encode_coeff (hf.add hg),AddMonoidAlgebra.coeff_add,Finsupp.add_apply,
    encode_coeff hf,encode_coeff hg]
  rfl

@[simp] theorem encode_zero : encode 0 = 0 := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rw [encode_coeff FiniteModes.zero]
  rfl

theorem encode_spike (i : ℤ) (a : ℂ) :
    encode (spike i a) = AddMonoidAlgebra.single i a := by
  apply AddMonoidAlgebra.coeff_injective
  ext k
  rw [encode_coeff (FiniteModes.spike_finite _ _),AddMonoidAlgebra.coeff_single]
  simp [spike,Finsupp.single_apply,eq_comm]

end KAM.I.Shell.Temporal
