import KAM.I.JetMonomial

/-! The positive-degree triangular iteration preserves the total degree
in the input. No arithmetic estimate is used at a finite cutoff. -/
noncomputable section
namespace KAM.I.Jet.HomModes
open Strip
open Wiener (X proj indices)

theorem constant {f : Seq} (hf : FiniteModes f) : HomModes 0 (fun _ => f) := by
  simpa using term (d := 0) (fun _ => 0) hf

theorem exponential {a : X → Coeffs} (h : ∀ i, HomModes i (fun x => a x i)) (n d j : ℕ) :
    HomModes j (fun x => expCoeff (a x) d n j) := by
  induction n generalizing d j with
  | zero => exact .zero
  | succ n ih =>
    cases j with
    | zero => exact constant (.spike_finite _ _)
    | succ j =>
      change HomModes (j+1) (fun x => ∑ i ∈ Finset.range (j+1),
        conv (a x (i+1)) (expCoeff (a x) (d+1) n (j-i)))
      apply HomModes.sum _ (fun i x => conv (a x (i+1)) (expCoeff (a x) (d+1) n (j-i)))
      intro i hi
      have he := (h (i+1)).mul (ih (d+1) (j-i))
      rw [show (i+1)+(j-i) = j+1 by have := Finset.mem_range.mp hi; omega] at he
      exact he

def readMode (r : ℝ) (N : ℕ) (k : ℤ) : X →L[ℝ] ℂ :=
  let A : X →ₗ[ℝ] ℂ := (LinearMap.proj k).comp ((unpack r).comp (proj N).toLinearMap)
  A.mkContinuous ((Wiener.weight r k)⁻¹) fun x => by
    change ‖Wiener.coeff (Wiener.weight r) (proj N x) k‖ ≤ _
    rw [le_inv_mul_iff₀ (Wiener.weight_pos _ _),Wiener.mul_norm_coeff (Wiener.weight_pos r)]
    exact (Wiener.norm_apply_le _ k).trans (Wiener.proj_norm N x)

theorem input (r : ℝ) (N : ℕ) (k : ℤ) :
    HomModes 1 (fun x => spike k (unpack r (proj N x) k)) := by
  convert term (d := 1) (fun _ => readMode r N k) (.spike_finite k 1) using 1
  funext x i
  rw [Fin.prod_univ_one,Pi.smul_apply,smul_eq_mul]
  by_cases hi : i = k
  · simp only [spike,if_pos hi,mul_one]; rfl
  · simp [spike,hi]

theorem comp (r : ℝ) (N : ℕ) {a : X → Coeffs}
    (h : ∀ i, HomModes i (fun x => a x i)) (n j : ℕ) :
    HomModes (j+1) (fun x => composition (indices N) (unpack r (proj N x)) (a x) n j) := by
  simp only [composition,Finset.sum_apply]
  apply HomModes.sum _ (fun k x => waveCoeff (unpack r (proj N x)) (a x) n k j)
  intro k _
  have he := exponential (a := fun x => mode k • a x)
    (fun i => (h i).scale (mode k)) n 0 j
  have hh := (input r N k).mul he
  rw [Nat.add_comm] at hh
  exact hh

theorem recurrence (ω r : ℝ) (N n m j : ℕ) :
    HomModes j (fun x => iterate ω (indices N) (unpack r (proj N x)) n m j) := by
  induction m generalizing j with
  | zero => exact .zero
  | succ m ih =>
    cases j with
    | zero => exact .zero
    | succ j =>
      exact (comp r N (a := fun x => iterate ω (indices N) (unpack r (proj N x)) n m)
        ih n j).inverse (divisor ω)

end KAM.I.Jet.HomModes
