import KAM.I.GridInputs
import KAM.I.GridSelection

/-! Applying the star calculation on the constructed bidisk. -/
noncomputable section
namespace KAM.I.Shell.Box
open Wiener (X)
variable {ω τ γ C r s A ν B : ℝ} {a b : X} {p m : ℕ}

theorem slice_cosine {q : ℕ} (h : Box ω τ γ C r q ν A a b)
    (ha : LowCosine r a) (hb : HighCosine r p q b) (hp : 1 < p)
    (hω : Irrational ω) (hs : 0 ≤ s) {η : ℝ} (hη : 0 ≤ η) (hη' : η ≤ 1) :
    Jet.SolutionDisk ω s (Jet.highForce p q r A (A*ν) η) (h.slice s η) := by
  have ht := h.solution hω hs hη hη'
  rw [← Complex.ofReal_one,h.load_eq,input,mul_one,mul_comm ((A*ν)⁻¹),
    cosines ha hb hp] at ht
  rw [show (A*(q:ℝ))⁻¹/2 = 1/(2*(A*q)) by rw [← one_div];ring,
    show (A*ν)⁻¹ * ((q:ℝ)^(-r)/2) = (q:ℝ)^(-r)/(2*(A*ν)) by ring] at ht
  exact ht

theorem leading (h : Box ω τ γ C r (p+m:ℕ) ν A a b)
    (ha : LowCosine r a) (hb : HighCosine r p (p+m) b) (hp : 1 < p) (hm : m ≤ p)
    (hω : Irrational ω) (hs : 0 ≤ s)
    (hd : Fit.Bidisk (h.difference s) (Metric.ball 0 2) B) :
    Jet.gridConstant ω A m * Strip.K ω (r-s) (p+m) ≤
      (m.factorial:ℝ)*‖Fit.pairCoeff (h.difference s) m 0‖ := by
  apply Jet.mixed_star hω hs h.pos (mul_pos h.pos h.npos) hp hm hd
    (h.slice_cosine ha hb hp hω hs (η := 0) le_rfl zero_le_one)
  intro η h1 h2
  refine ⟨_,h.slice_cosine ha hb hp hω hs h1.le h2,?_⟩
  intro x _ _
  simp [difference,slice]

theorem test {t : ℝ} {q : ℕ}
    (h : Box ω τ γ C r q (min (q:ℝ) (1/t)) A a b)
    (ha : LowCosine r a) (hb : HighCosine r p q b) (hb' : ‖b‖ ≤ 1)
    (hp : 1 < p) (hm : m ≤ p) (he : q = p+m) (hω : Irrational ω) (hs : 0 ≤ s)
    (hd : Fit.Bidisk (h.difference s) (Metric.ball 0 2)
      (B*Strip.phi ω (r-s) (min (q:ℝ) (1/t)))) :
    Fit.PhysicalTest m q ω (r-s) t A A (Jet.gridConstant ω A m) B (actual ω r s) a := by
  subst q
  refine ⟨b,hb',h.difference s,Metric.ball 0 2,hd,?_,h.leading ha hb hp hm hω hs hd⟩
  intro x y hx hy hx' hy'
  have h1 := h.real_point hω hs hx hy.le hx' hy'
  have h2 := h.real_point hω hs hx (le_refl 0) hx' (by simp)
  rw [mul_zero,Complex.ofReal_zero,zero_smul,add_zero] at h2
  rw [difference,h1,h2]
  rfl

end KAM.I.Shell.Box
