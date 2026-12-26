import KAM.I.JetTest
import KAM.I.JetMixed

/-! Real weighted cosine inputs and their physical Fourier coefficients. -/
namespace KAM.I.Jet
open Strip
open Wiener (X indices)

theorem spike_size (r : ℝ) (k : ℤ) (x : ℂ) :
    Wiener.size (Wiener.weight r) (spike k x) = Wiener.weight r k * ‖x‖ := by
  rw [Wiener.size,tsum_eq_single k]
  · simp [spike]
  · intro i hi; simp [spike,hi]

theorem cosine {p q : ℕ} {r : ℝ} (hr : 0 ≤ r) (hp : 0 < p) (hpq : p ≤ q) :
    ∃ a : X, ‖a‖ ≤ 1 ∧ ∀ k : ℤ, unpack r a k =
      if k = (p:ℤ) ∨ k = -(p:ℤ) then (((q:ℝ)^(-r)/2:ℝ):ℂ) else 0 := by
  let w := (q:ℝ)^(-r)/2
  let f := spike p (w:ℂ) + spike (-(p:ℤ)) (w:ℂ)
  have hm := ((mem_spike 1 p (w:ℂ)).add (mem_spike 1 (-(p:ℤ)) (w:ℂ))).1
  have hf (k : ℤ) : f k =
      if k = (p:ℤ) ∨ k = -(p:ℤ) then (w:ℂ) else 0 := by
    simp only [f,Pi.add_apply,spike]
    split_ifs <;> first | omega | simp
  have hre : RealSeq f := by
    intro k
    rw [hf,hf]
    simp [neg_eq_iff_eq_neg,or_comm,apply_ite (starRingEnd ℂ)]
  obtain ⟨a,ha⟩ := pack_real hr hm hre (by change f 0 = _; rw [hf,if_neg (by omega)])
  refine ⟨a,?_,fun k => by rw [ha]; exact hf k⟩
  rw [unpack_norm r a,ha]
  have h1 := (analytic_weight hr (mem_spike 1 p (w:ℂ))).1
  have h2 := (analytic_weight hr (mem_spike 1 (-(p:ℤ)) (w:ℂ))).1
  have hu := (analytic_weight hr hm).1
  have hle : Wiener.size (Wiener.weight r) f ≤
      Wiener.size (Wiener.weight r) (spike p (w:ℂ)) +
      Wiener.size (Wiener.weight r) (spike (-(p:ℤ)) (w:ℂ)) := by
    rw [Wiener.size,Wiener.size,Wiener.size,← h1.tsum_add h2]
    apply hu.tsum_le_tsum _ (h1.add h2)
    intro k
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le _ _) (Wiener.weight_pos r k).le
  apply hle.trans
  have hqp := hp.trans_le hpq
  have hw : 0 ≤ w := by unfold w; positivity
  rw [spike_size,spike_size,Wiener.weight_neg,Wiener.weight_of_nat hp,
    Complex.norm_real,Real.norm_of_nonneg hw]
  have h : (p:ℝ)^r ≤ (q:ℝ)^r := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hpq) hr
  apply (add_le_add (mul_le_mul_of_nonneg_right h hw) (mul_le_mul_of_nonneg_right h hw)).trans
  unfold w
  rw [Real.rpow_neg (by positivity)]
  have hq : 0 < (q:ℝ)^r := by positivity
  exact le_of_eq (by field_simp; ring)

end KAM.I.Jet
