import KAM.III.PairQuietJetScale
import Mathlib.Analysis.Complex.Liouville

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Slow Metric

theorem eval_deriv_inside {s ρ B : ℝ} {f : Seq}
    (hρ : 0 < ρ) (hf : Mem s f) (hb : ∀ z ∈ tube s, ‖eval f z‖ ≤ B)
    {z : ℂ} (hz : z ∈ tube (s-ρ)) :
    ‖eval (D f) z‖ ≤ (2/ρ)*B := by
  have hR : 0 < ρ/2 := half_pos hρ
  change |z.im| ≤ s-ρ at hz
  have hin (w : ℂ) (hw : ‖w-z‖ ≤ ρ/2) : |w.im| < s := by
    have h := (Complex.abs_im_le_norm (w-z)).trans hw
    have he := abs_add_le (w-z).im z.im
    rw [Complex.sub_im,sub_add_cancel] at he
    rw [Complex.sub_im] at h
    exact he.trans_lt (by linarith only [h,hz,hρ])
  have hf' : DiffContOnCl ℂ (eval f) (ball z (ρ/2)) := by
    refine ⟨fun w hw => (hf.hasDeriv (hin w (le_of_lt (mem_ball_iff_norm.mp hw)))).differentiableAt.differentiableWithinAt,?_⟩
    intro w hw
    have hw' := closure_ball_subset_closedBall hw
    exact (hf.hasDeriv (hin w (mem_closedBall_iff_norm.mp hw'))).continuousAt.continuousWithinAt
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hR hf' (fun w hw =>
    hb w (hin w (mem_sphere_iff_norm.mp hw).le).le)
  rw [(hf.hasDeriv (show |z.im| < s by linarith only [hz,hρ])).deriv] at h
  exact h.trans_eq (by ring)

theorem eval_jet_strip_bound {n : ℕ} (hn : 0 < n) {f : Seq} {B : ℝ}
    (hf : Mem (Flow.radius n) f) (hb : ∀ z ∈ tube (Flow.radius n), ‖eval f z‖ ≤ B)
    {d : ℕ} (hd : d ≤ 7) :
    Mem (flowWidth n) (jet d f) ∧
    ∀ z ∈ tube (flowWidth n), ‖eval (jet d f) z‖ ≤ (65536*(n:ℝ))^d * B := by
  let ρ := flowWidth n
  let R := Flow.radius n
  have hρ : 0 < ρ := flowWidth_pos hn
  have he : 2/ρ=65536*(n:ℝ) := by
    unfold ρ flowWidth Relative.narrow
    push_cast
    field_simp
    ring
  have hR : R=8*ρ := by
    unfold R ρ Flow.radius flowWidth Slow.width Relative.narrow
    push_cast
    ring
  have h (k : ℕ) : Mem (R-k*ρ) (jet k f) ∧
      ∀ z ∈ tube (R-k*ρ), ‖eval (jet k f) z‖ ≤ (2/ρ)^k*B := by
    induction k with
    | zero => simpa only [R,Nat.cast_zero,zero_mul,sub_zero,pow_zero,one_mul,jet,LinearMap.id_apply] using And.intro hf hb
    | succ k ih =>
      have hk : R-((k+1:ℕ):ℝ)*ρ = R-(k:ℝ)*ρ-ρ := by rw [Nat.cast_succ]; ring
      rw [hk]
      refine ⟨(ih.1.derivative hρ).1,fun z hz => ?_⟩
      have hh := eval_deriv_inside hρ ih.1 ih.2 hz
      exact hh.trans_eq (by rw [pow_succ]; ring)
  have hd' : (d:ℝ) ≤ 7 := by exact_mod_cast hd
  have hd₀ : ρ ≤ R-(d:ℝ)*ρ := by nlinarith only [hd',hρ,hR]
  refine ⟨((h d).1.restrict hd₀).1,fun z hz => ?_⟩
  rw [← he]
  exact (h d).2 z (hz.trans hd₀)

end KAM.III.History
