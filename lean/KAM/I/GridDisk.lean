import KAM.I.FitBidisk
import KAM.I.GridRadius

/-! Connection between the physical real tests and normalized complex disks. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Wiener (L1 X)
open Grid

variable {m : ℕ} {F : X → X} {a b : X} {u v c C K : ℝ}

theorem grid_from_disk {g : ℂ → ℂ → L1} {S : Set ℂ} (hu : 0 < u) (hv : 0 < v)
    (d : Bidisk g S (C*K))
    (ht : ∀ x y : ℝ, 0 ≤ x → 0 < y → u*x ≤ 1/2 → v*y ≤ 1/2 →
      g (↑(v*y)) (↑(u*x)) = v • (F (x • a+y • b) - F (x • a)).val)
    (hl : c*K ≤ (m.factorial:ℝ)*‖pairCoeff g m 0‖) :
    Nonempty (QuotientData m F a b u v c C K) := by
  let p (i j : ℕ) : X := ⟨_,d.in_real i j⟩
  refine ⟨⟨p,d.coeff_bound,hl,?_⟩⟩
  intro x y hx hy hx' hy'
  have he := d.expansion m (x := u*x) (by rwa [abs_of_nonneg (by positivity : 0 ≤ u*x)])
    (mul_pos hv hy) hy'
  rw [ht x y hx hy hx' hy'] at he
  have hs (w : L1) : (v*y)⁻¹ • v • w = y⁻¹ • w := by
    rw [smul_smul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hv.ne',mul_one]
  rw [hs] at he
  apply tendsto_subtype_rng.mpr
  simp only [rect,row_val]
  exact he

theorem ray_from_disk {f : ℂ → L1} {B : ℝ} (hu : 0 < u) (hb : 0 < B)
    (hd : DiffContOnCl ℂ f (ball 0 1)) (hf : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B)
    (ht : ∀ x : ℝ, 0 ≤ x → u*x ≤ 1/2 → f (↑(u*x)) = (F (x • a)).val)
    (hl : diskCoeff f (m+1) ≠ 0) : Nonempty (RayData m F a) := by
  have hr (x : ℝ) (hx : 0 < x) (hx' : x < 1/2) : f x ∈ X := by
    have h := ht (x/u) (by positivity) (by rw [mul_div_cancel₀ _ hu.ne']; exact hx'.le)
    rw [mul_div_cancel₀ _ hu.ne'] at h
    rw [h]
    exact Subtype.property _
  obtain ⟨p,hp,hp',hs⟩ := disk_real_series hd hf hr
  apply ray_of_series p hu hb hp'
  · intro h
    exact hl (by rw [← hp,h]; rfl)
  intro x hx hx'
  have hlt : |u*x| < 1 := by rw [abs_of_nonneg (by positivity)]; linarith
  exact (hs _ hlt _ (ht x hx hx')).comp (tendsto_atTop_mono
    (fun n : ℕ => (Nat.le_succ n).trans (Nat.le_add_left (n+1) (m+1))) tendsto_id)

end KAM.I.Fit
