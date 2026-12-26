import KAM.I.JetWiener
import KAM.I.WienerProject

/-! A real cosine in weighted coordinates. The chart absorbs its input weight. -/
noncomputable section
namespace KAM.II
open KAM.I
open Wiener (X L1)
open scoped ComplexConjugate

def pairVector (L : ℕ) (z : ℂ) : L1 :=
  lp.single (E := fun _ : ℤ => ℂ) 1 (L:ℤ) (z/2) +
    lp.single (E := fun _ : ℤ => ℂ) 1 (-(L:ℤ)) (conj z/2)

variable {L N : ℕ}

theorem pairVector_apply (hL : 0 < L) (z : ℂ) (i : ℤ) :
    pairVector L z i =
      if i = (L:ℤ) then z/2 else if i = -(L:ℤ) then conj z/2 else 0 := by
  rw [pairVector,lp.coeFn_add,Pi.add_apply]
  by_cases h : i = (L:ℤ)
  · subst i
    rw [lp.single_apply_self,lp.single_apply_ne _ _ _ (by omega),add_zero,if_pos rfl]
  rw [lp.single_apply_ne _ _ _ h,zero_add,if_neg h]
  split
  · rename_i e
    subst i
    exact lp.single_apply_self _ _ _
  · rename_i e
    exact lp.single_apply_ne _ _ _ e

theorem pairVector_mem (hL : 0 < L) (z : ℂ) : pairVector L z ∈ X := by
  constructor
  · rw [pairVector_apply hL,if_neg (by omega),if_neg (by omega)]
  intro i
  change pairVector L z (-i) = (starRingEnd ℂ) (pairVector L z i)
  rw [pairVector_apply hL,pairVector_apply hL]
  split_ifs <;> first | omega | simp [show (starRingEnd ℂ) 2 = 2 by rw [← one_add_one_eq_two,map_add,map_one]]

def cosine (L : ℕ) (z : ℂ) (_hz : ‖z‖ = 1) : X :=
  if h : 0 < L then ⟨pairVector L z,pairVector_mem h z⟩ else 0

theorem cosine_apply (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) (i : ℤ) :
    (cosine L z hz).val i =
      if i = (L:ℤ) then z/2 else if i = -(L:ℤ) then conj z/2 else 0 := by
  rw [cosine,dif_pos hL]
  exact pairVector_apply hL z i

theorem cosine_norm (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) : ‖cosine L z hz‖ = 1 := by
  change ‖(cosine L z hz).val‖ = _
  rw [Wiener.norm_eq,tsum_eq_sum (s := {(L:ℤ),-(L:ℤ)})]
  · rw [Finset.sum_pair (by omega),cosine_apply hL,cosine_apply hL,
      if_pos rfl,if_neg (by omega),if_pos rfl]
    norm_num [norm_div,hz]
  · intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton] at hi
    rw [cosine_apply hL,if_neg (by omega),if_neg (by omega),norm_zero]

theorem cosine_unpack (r : ℝ) (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) (i : ℤ) :
    Jet.unpack r (cosine L z hz) i =
      if i = (L:ℤ) then (Complex.ofReal ((L:ℝ)^(-r)))*z/2 else
      if i = -(L:ℤ) then (Complex.ofReal ((L:ℝ)^(-r)))*conj z/2 else 0 := by
  change (cosine L z hz).val i / (Wiener.weight r i:ℂ) = _
  rw [cosine_apply hL,Real.rpow_neg (by positivity),Complex.ofReal_inv]
  split_ifs with h k
  · subst i
    rw [Wiener.weight_of_nat hL,div_eq_mul_inv (z/2)]; ring
  · subst i
    rw [Wiener.weight_neg,Wiener.weight_of_nat hL,div_eq_mul_inv (conj z/2)]; ring
  · rw [zero_div]

theorem cosine_proj (hL : 0 < L) (z : ℂ) (hz : ‖z‖ = 1) :
    Wiener.proj L (cosine L z hz) = cosine L z hz := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply,cosine_apply hL]
  split_ifs <;> first | rfl | omega

theorem cosine_hidden (hL : N < L) (z : ℂ) (hz : ‖z‖ = 1) :
    Wiener.proj N (cosine L z hz) = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply,cosine_apply (by omega : 0 < L)]
  split_ifs <;> first | rfl | omega

end KAM.II
