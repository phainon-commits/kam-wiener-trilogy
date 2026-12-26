import KAM.I.Wiener
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! Symmetric Fourier projections on the real zero-mean Wiener space.
Coordinates are stored in the weighted chart of Wiener.lean. -/

open Filter Topology
open scoped ComplexConjugate
noncomputable section
namespace KAM.I.Wiener

def indices (N : ℕ) : Finset ℤ := Finset.Icc (-(N:ℤ)) (N:ℤ)

@[simp] theorem mem_indices (N : ℕ) (k : ℤ) : k ∈ indices N ↔ k.natAbs ≤ N := by
  rw [indices, Finset.mem_Icc]
  omega

theorem indices_cofinal : Tendsto indices atTop atTop := by
  apply tendsto_atTop.2
  intro s
  filter_upwards [eventually_ge_atTop (s.sup Int.natAbs)] with n hn
  intro i hi
  exact (mem_indices n i).mpr ((Finset.le_sup hi).trans hn)

def clip (N : ℕ) (a : L1) : L1 :=
  ∑ i ∈ indices N, lp.single (E := fun _ : ℤ => ℂ) 1 i (a i)

theorem clip_apply (N : ℕ) (a : L1) (i : ℤ) :
    clip N a i = if i.natAbs ≤ N then a i else 0 := by
  unfold clip
  rw [lp.coeFn_sum, Finset.sum_apply]
  by_cases h : i.natAbs ≤ N
  · rw [if_pos h, Finset.sum_eq_single_of_mem i ((mem_indices N i).mpr h)]
    · exact lp.single_apply_self (E := fun _ : ℤ => ℂ) 1 i (a i)
    · intro j _ hji
      exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) 1 j (a j) hji.symm
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro j hj
    have hij : i ≠ j := fun he => h ((mem_indices N i).mp (he.symm ▸ hj))
    exact lp.single_apply_ne (E := fun _ : ℤ => ℂ) 1 j (a j) hij

theorem clip_sum (N : ℕ) (a : L1) :
    ‖clip N a‖ + ‖a - clip N a‖ = ‖a‖ := by
  rw [norm_eq, norm_eq, norm_eq a, ← (summable _).tsum_add (summable _)]
  apply tsum_congr
  intro k
  simp only [lp.coeFn_sub, Pi.sub_apply, clip_apply]
  split <;> simp

theorem clip_norm (N : ℕ) (a : L1) : ‖clip N a‖ ≤ ‖a‖ :=
  (le_add_of_nonneg_right (norm_nonneg _)).trans (clip_sum N a).le

theorem clip_mem (N : ℕ) (a : X) : clip N a.val ∈ X := by
  constructor
  · simp [clip_apply, a.property.1]
  · intro i
    simp only [clip_apply, Int.natAbs_neg, a.property.2]
    split <;> simp

def projLinear (N : ℕ) : X →ₗ[ℝ] X where
  toFun a := ⟨clip N a.val, clip_mem N a⟩
  map_add' a b := by
    apply Subtype.ext
    apply lp.ext
    funext i
    change clip N (a.val + b.val) i = (clip N a.val + clip N b.val) i
    simp only [lp.coeFn_add, Pi.add_apply, clip_apply]
    split <;> simp
  map_smul' c a := by
    apply Subtype.ext
    apply lp.ext
    funext i
    change clip N (c • a.val) i = (c • clip N a.val) i
    simp only [lp.coeFn_smul, Pi.smul_apply, clip_apply]
    split <;> simp

def proj (N : ℕ) : X →L[ℝ] X :=
  (projLinear N).mkContinuous 1 fun a => by rw [one_mul]; exact clip_norm N a.val

theorem proj_apply (N : ℕ) (a : X) (k : ℤ) :
    (proj N a).val k = if k.natAbs ≤ N then a.val k else 0 := clip_apply N _ k

theorem coeff_proj (N : ℕ) (a : X) (r : ℝ) (k : ℤ) :
    coeff (weight r) (proj N a) k =
      if k.natAbs ≤ N then coeff (weight r) a k else 0 := by
  simp only [coeff, proj_apply]
  split <;> simp

theorem proj_sum (N : ℕ) (a : X) : ‖proj N a‖ + ‖a - proj N a‖ = ‖a‖ :=
  clip_sum N a.val

theorem proj_norm (N : ℕ) (a : X) : ‖proj N a‖ ≤ ‖a‖ := clip_norm N a.val

theorem proj_idem (N : ℕ) (a : X) : proj N (proj N a) = proj N a := by
  apply Subtype.ext
  apply lp.ext
  funext k
  simp only [proj_apply]
  split <;> simp

theorem tendsto_proj (a : X) : Tendsto (fun N => proj N a) atTop (𝓝 a) := by
  apply tendsto_subtype_rng.mpr
  exact (lp.hasSum_single (p := 1) (by simp) a.val).comp indices_cofinal

end KAM.I.Wiener
