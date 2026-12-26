import KAM.I.JetHomogeneous
import KAM.I.GridExtract
import KAM.I.JetTheorem

/-! Real interpolation of a single mixed row. Constants depend only
on the degree, even when the cutoff tends to infinity. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X proj indices)

theorem component_row {d : ℕ} (A : ContinuousMultilinearMap ℝ (fun _ : Fin d => X) X)
    (a b : X) (s : ℝ) (k : ℤ) :
    ∃ c : ℕ → ℂ, ∀ t : ℝ, unpack s (A (fun _ => t • a + b)) k = row (d+1) c t := by
  classical
  let u := fun S : Finset (Fin d) =>
    unpack s (A (S.piecewise (fun _ => a) (fun _ => b))) k
  refine ⟨fun j => ∑ S : Finset (Fin d), if S.card = j then u S else 0,fun t => ?_⟩
  have he := diag_expand A.toMultilinearMap a b t
  change A (fun _ => t • a + b) = ∑ S : Finset (Fin d),
    t ^ S.card • A (S.piecewise (fun _ => a) (fun _ => b)) at he
  rw [he,map_sum,Finset.sum_apply,row]
  simp only [map_smul,Pi.smul_apply,Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.range (d+1))]
  apply Finset.sum_congr rfl
  intro S _
  have hs : S.card ≤ d := by simpa using Finset.card_le_univ S
  rw [Finset.sum_eq_single_of_mem S.card (Finset.mem_range.mpr (by omega))]
  · rw [if_pos rfl]
  · intro i _ hne
    rw [if_neg (Ne.symm hne),smul_zero]

theorem row_derivative (m : ℕ) (c : ℕ → ℂ) :
    HasDerivAt (row (m+2) c) (c 1) 0 := by
  let f := row (m+1) (fun j => c (j+1))
  have hf : DifferentiableAt ℝ f 0 := by
    unfold f row
    fun_prop
  have hz : f 0 = c 1 := by simp [f,row_step]
  have hd := ((hasDerivAt_id' (0:ℝ)).smul hf.hasDerivAt).const_add (c 0)
  rw [one_smul,zero_smul,zero_add,hz] at hd
  rw [show row (m+2) c = fun t => c 0 + t • f t by funext t; exact row_step (m+1) c t]
  exact hd

theorem supported_proj {r : ℝ} {x : X} {N : ℕ}
    (h : Supported (indices N) (unpack r x)) : proj N x = x := by
  apply unpack_inj r
  funext i
  change Wiener.coeff _ (proj _ x) i = _
  rw [Wiener.coeff_proj]
  split
  · rfl
  · rename_i hi
    exact (h i (by simpa using hi)).symm

theorem Extends.coeff_test {ω r s : ℝ} {Q : X → X} {n N : ℕ}
    (h : Extends ω r s (n+1) Q) (hs : 0 ≤ s) (a b : X) (k : ℤ)
    (ht : ∀ t : ℝ, Supported (indices N) (unpack r (t • a + b)))
    {B : ℝ} {v : ℂ} (hd : HasDerivAt (fun t : ℝ => unpack s (Q (t • a+b)) k) v 0)
    (hb : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → ‖unpack s (Q (t • a+b)) k‖ ≤ B) :
    ‖v‖ ≤ extractCost (n+1) * B := by
  obtain ⟨A,hA⟩ := finite_homogeneous ω r s hs N (n+1) (by omega)
  obtain ⟨c,hc⟩ := component_row A a b s k
  have he (t : ℝ) : unpack s (Q (t • a+b)) k = row (n+2) c t := by
    rw [← hc,hA,supported_proj (ht t),h N _ (ht t)]
  simp_rw [he] at hd hb
  rw [hd.unique (row_derivative n c)]
  exact coeff_bound (n+1) hb 1 (by omega)

end KAM.I.Jet
