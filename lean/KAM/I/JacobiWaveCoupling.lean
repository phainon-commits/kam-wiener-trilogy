import KAM.I.JacobiWaveCurve
import KAM.I.JacobiWaveBand

/-! A uniform shell bound supplies simultaneous real and disk data. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology
open Wiener (X L1)

variable {ω τ γ C r s t c B : ℝ} {x : X} {n : ℕ}

theorem actual_zero (hw : Irrational ω) (r s : ℝ) : actual ω r s 0 = 0 := by
  apply Jet.unpack_inj s
  rw [map_zero]
  have he : Solution ω 0 (Jet.unpack r 0) 0 := by
    rw [map_zero]
    have hd : D 0 = 0 := map_zero (Coeff.diagonal mode)
    refine ⟨rfl,mem_zero _,?_,?_,?_⟩
    · rw [hd]; exact mem_zero _
    · rw [hd,size_zero]; norm_num
    · intro y _
      simp [Flux.defect,Newton.lift,eval]
      ring
  exact actual_identify hw le_rfl he (fun _ => by simp)
    (by simp [Wiener.Mem])

theorem level_cast (n : ℕ) : (Fit.size n:ℝ) = level n := by simp [Fit.size,level]

theorem Regime.curve_actual (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hx : ‖x‖ ≤ 1) (hs : 0 ≤ s) {R : ℝ} (hr : 0 < R)
    (hm : 2*R ≤ small τ C r / level n) (y : ℝ) (hy : 0 < y) (hy' : y ≤ 1/2) :
    Shell.curve ω τ C r s R n (Jet.unpack r x) y =
      (actual ω r s ((R*y) • Fit.pref n x)).val := by
  have ha := allowed_disk hr hm (z := (y:ℂ))
    (by simp [abs_of_pos hy]; linarith)
  rw [← Complex.ofReal_mul] at ha
  have ht : RealParameter τ C r (↑(R*y)) := ⟨rfl,ha.le h.positive⟩
  unfold Shell.curve
  rw [← Complex.ofReal_mul,← h.actual_pref hw hx hs ht]
  exact Fit.chart_coeff _ _

theorem Regime.disk_pack (h : Regime ω τ γ C r) (hx : ‖x‖ ≤ 1)
    (hs : 0 ≤ s) {R : ℝ} (hr : 0 < R) (hm : 2*R ≤ small τ C r / level n) :
    Jet.SolutionDisk ω s ((R:ℂ) • Jet.unpack r (Fit.pref n x))
      (Shell.curve ω τ C r s R n (Jet.unpack r x)) := by
  rw [pref_cut]
  exact h.curve_disk (from_unit r x hx) hs hr hm

theorem Regime.to_disk (h : Regime ω τ γ C r) (hw : Irrational ω)
    (hs : 0 ≤ s) (hr : s ≤ r) (hk : BddAbove (Set.range (Strip.K ω (r-s))))
    (hc : 0 < c) (hc' : 8*c ≤ small τ C r)
    (ht : 0 < t) (ht' : t ≤ small τ C r)
    (A H : X → ℕ → ℝ)
    (high : ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, c < t*level n →
      Wiener.size (Wiener.weight s)
        (incrementAt ω τ C r n (Jet.unpack r x) t 1) ≤ t * H x n)
    (low : ∀ x : X, ‖x‖ ≤ 1 → ∀ n : ℕ, ∀ z : ℂ, ‖z‖ = 2*c/level n →
      Wiener.size (Wiener.weight s)
        (incrementAt ω τ C r n (Jet.unpack r x) z 1) ≤ ‖z‖ * A x n) :
    Fit.DiskData ω r s c t A H (actual ω r s) := by
  have hz : RealParameter τ C r (t:ℂ) := ⟨rfl,by simpa [abs_of_pos ht] using ht'⟩
  refine ⟨actual_zero hw r s,fun x hx => h.actual_limit hw hx hs hr hk hz,?_,?_⟩
  · intro x hx i hi
    rw [Jet.unpack_norm s,map_sub,h.actual_pref hw hx hs hz,h.actual_pref hw hx hs hz]
    rw [level_cast] at hi
    exact high x hx i hi
  intro x hx i
  rw [level_cast]
  let R := 2*c/level i
  have hl := level_pos i
  have hR : 0 < R := by unfold R; positivity
  have hm : 2*R ≤ small τ C r / level i := by
    unfold R
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) hl.le
  have hm' : 2*R ≤ small τ C r / level (i+1) := by
    unfold R
    rw [show level (i+1) = 2*level i by linarith [level_succ i]]
    field_simp
    linarith
  let f := Jet.unpack r x
  refine ⟨Shell.curve ω τ C r s R (i+1) f,Shell.curve ω τ C r s R i f,
    h.disk_pack hx hs hR hm',h.disk_pack hx hs hR hm,
    h.curve_actual hw hx hs hR hm',h.curve_actual hw hx hs hR hm,?_⟩
  intro z h₁
  have h₂ : ‖(R:ℂ)*z‖ = R := by
    rw [norm_mul,h₁,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR]
  have h₃ := low x hx i _ h₂
  rw [h₂] at h₃
  have d : Data r f := from_unit r x hx
  have hp := chart_read (h.prefix_mem d hs (allowed_disk hR hm (z := z)
    (by linarith))).1
  have hq := chart_read (h.prefix_mem d hs (allowed_disk hR hm' (z := z)
    (by linarith))).1
  unfold Shell.curve
  rw [Wiener.norm_sub (Wiener.weight_pos s)]
  unfold Jet.read at hp hq
  rw [hq,hp]
  exact h₃

end KAM.I.Shell
