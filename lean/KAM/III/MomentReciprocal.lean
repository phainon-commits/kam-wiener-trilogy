import KAM.I.NewtonReal
import KAM.III.MomentSeries
import KAM.I.JetFourier

/-! The same Neumann series gives the reciprocal in all regular weights. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}

def recip (f : Strip.Seq) := series (power (-f))

theorem unit_bound (h : Regular W) : Bound W unit 1 := by
  simpa [h.zero, unit] using Bound.spike_bound W 0 1

theorem Bound.neg (h : Bound W f a) : Bound W (-f) a := by
  exact ⟨by simpa using h.mem, by simpa using h.le⟩

theorem Bound.reciprocal (h : Bound W f (1/2)) (hw : Regular W) :
    Bound W (recip f) 2 := by
  have hs := hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  exact series_bound (fun n => h.neg.pow hw n) hw.pos hs.summable (by rw [hs.tsum_eq];norm_num)

theorem strip_reg (hp : 0 ≤ ρ) : Regular (weight ρ) :=
  ⟨weight_pos _,weight_zero _,weight_add hp⟩

theorem recip_eval (h : Bound (weight ρ) f (1/2)) (hr : 0 ≤ ρ) {z : ℂ} (hz : |z.im| ≤ ρ) :
    (1 + eval f z) * eval (recip f) z = 1 := by
  have hm := (unstrip h).1
  have hpow (n : ℕ) := unstrip (h.neg.pow (strip_reg hr) n)
  have hs : Summable (fun n => size ρ (power (-f) n)) :=
    Summable.of_nonneg_of_le (fun _ => size_nonneg ..) (fun n => (hpow n).2)
      (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  have he : ‖eval (-f) z‖ < 1 :=
    (hm.neg.eval_bound hz).trans_lt ((unstrip h.neg).2.trans_lt (by norm_num))
  rw [recip,eval_series (fun n => (hpow n).1) hs hz]
  simp_rw [hm.neg.eval_power hz]
  rw [tsum_geometric_of_norm_lt_one he,eval_neg,sub_neg_eq_add,mul_inv_cancel₀]
  have hn : eval (-f) z ≠ 1 := by
    intro heq
    rw [heq,norm_one] at he
    exact lt_irrefl _ he
  rw [eval_neg] at hn
  simpa using sub_ne_zero.mpr (Ne.symm hn)

theorem recip_identity (h : Bound (weight ρ) f (1/2)) (hr : 0 ≤ ρ) :
    conv (unit+f) (recip f) = unit := by
  have hm := (unstrip h).1
  have hi := (unstrip (h.reciprocal (strip_reg hr))).1
  have ha := ((unit_mem ρ).add hm).1
  refine (ha.product hi hr).1.eval_ext (unit_mem ρ) hr hr ?_
  intro x
  have hz : |(x:ℂ).im| ≤ ρ := by simpa
  rw [ha.eval_conv hi hz,(unit_mem ρ).eval_add hm hz,eval_unit]
  exact recip_eval h hr hz

theorem recip_real (h : Bound (weight ρ) f (1/2)) (hr : 0 ≤ ρ) (hf : RealSeq f) :
    RealSeq (recip f) :=
  (unit_real.plus hf).inverted hr ((unit_mem ρ).add (unstrip h).1).1
    (unstrip (h.reciprocal (strip_reg hr))).1 (recip_identity h hr)

end KAM.III.Moment
