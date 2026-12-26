import KAM.I.FitCauchy

/-! Uniform extraction by real difference quotients. -/
open Filter Topology Metric
noncomputable section
namespace KAM.I.Fit
open Grid
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
variable {f : ℂ → Y} {B : ℝ}

def extract (i : ℕ) (f : ℂ → Y) (x : ℝ) :=
  (x^i)⁻¹ • (f x - row i (diskCoeff f) x)

theorem extract_error (hd : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B)
    (i : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    dist (diskCoeff f i) (extract i f x) ≤ x*(2*B) := by
  have h := disk_row hd (x := x) (by rw [abs_of_pos hx]; linarith)
  have hs : Tendsto (fun n => i+(n+1)) atTop atTop :=
    tendsto_atTop_mono (fun n : ℕ => (Nat.le_succ n).trans (Nat.le_add_left (n+1) i)) tendsto_id
  rw [dist_comm,dist_eq_norm]
  have hl : Tendsto (fun n => (x^i)⁻¹ •
      (row (i+(n+1)) (diskCoeff f) x - row i (diskCoeff f) x)) atTop (𝓝 (extract i f x)) :=
    ((h.comp hs).sub_const _).const_smul _
  apply le_of_tendsto (hl.sub_const (diskCoeff f i)).norm
  refine Eventually.of_forall fun n => ?_
  rw [row_split,add_sub_cancel_left,inv_smul_smul₀ (by positivity : x^i ≠ 0)]
  have e := row_err (a := fun j => diskCoeff f (i+j))
    (show |x| ≤ 1/2 by rwa [abs_of_pos hx]) (fun j => disk_bound hb _) n
  simpa only [abs_of_pos hx,Nat.add_zero] using e

theorem extract_uniform {S : Set ℂ} {g : ℂ → ℂ → Y}
    (hd : ∀ z ∈ S, DiffContOnCl ℂ (g z) (ball 0 1))
    (hb : ∀ z ∈ S, ∀ w : ℂ, ‖w‖ = 1 → ‖g z w‖ ≤ B) (i : ℕ) :
    TendstoUniformlyOn (fun (x : ℝ) z => extract i (g z) x)
      (fun z => diskCoeff (g z) i) (𝓝[>] 0) S := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  have hl : Tendsto (fun x : ℝ => x*(2*B)) (𝓝[>] 0) (𝓝 (0*(2*B))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num)),
    hl.eventually (gt_mem_nhds (show 0*(2*B) < ε by simpa))] with x hx hx' hx''
  intro z hz
  exact lt_of_le_of_lt (extract_error (hd z hz) (hb z hz) i hx (le_of_lt hx')) hx''

theorem diskCoeff_hol {S : Set ℂ} {g : ℂ → ℂ → Y} (ho : IsOpen S)
    (hd : ∀ z ∈ S, DiffContOnCl ℂ (g z) (ball 0 1))
    (hb : ∀ z ∈ S, ∀ w : ℂ, ‖w‖ = 1 → ‖g z w‖ ≤ B)
    (hg : ∀ x : ℝ, 0 < x → x < 1/2 → DifferentiableOn ℂ (fun z => g z x) S)
    (i : ℕ) : DifferentiableOn ℂ (fun z => diskCoeff (g z) i) S := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    apply (extract_uniform hd hb i).tendstoLocallyUniformlyOn.differentiableOn _ ho
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))]
      with x hx hx'
    simp only [extract,row,← Complex.coe_smul]
    apply DifferentiableOn.const_smul
    apply (hg x hx hx').sub
    apply DifferentiableOn.fun_sum
    intro j hj
    exact (ih j (Finset.mem_range.mp hj)).const_smul _

end KAM.I.Fit
