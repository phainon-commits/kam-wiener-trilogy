import KAM.III.SharpResBound

/-! Both finite tests integrated against the same observed norm budget. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {h : SparsePairs hw}

def middle (ω : ℝ) (P : ℕ) (f : X) := Slow.band ω r 0 f (start P) (stop P)

theorem middle_real (ω : ℝ) (P : ℕ) (f : X) : RealSeq (middle ω P f) := by
  have hh (k : ℕ) : RealSeq (axis ω r 0 (proj k f)) := (Jet.unpack_real _ _).2
  intro n
  rw [middle,Slow.band,Pi.sub_apply,Pi.sub_apply,hh _ _,hh _ _,map_sub]

def awayLoss := offCharge+pathLoss

theorem awayLoss_pos : 0 < awayLoss := add_pos offCharge_pos pathLoss_pos

theorem Stages.middle_tests (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hft : ‖f‖ ≤ t)
    (hn : stop (h.P j) ≤ N) (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) :
    Bound (priced (h.P j)) (middle ω (h.P j) f)
      (resPrice (h.P j) (h.Q j) resLoss*‖proj N f‖) ∧
    Bound (away (h.P j)) (middle ω (h.P j) f)
      (awayLoss*unitScale (h.P j) (h.Q j)*decay (h.P j)*t) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hI := (start_bounds hp).2
  have hm : ‖proj (stop (h.P j)) f‖-‖proj (start (h.P j)) f‖ ≤ ‖proj N f‖ := by
    have hh := Wiener.proj_norm (stop (h.P j)) (proj N f)
    rw [Fit.nested hn] at hh
    exact (sub_le_self _ (norm_nonneg _)).trans hh
  constructor
  · have hh := test_band (f:=f) h reg hI hf le_rfl (priced_nn (h.P j))
      (fun _ hl hl' _ hg he z hz => a.priced_column reg (hg.trans hf) he
        (hg.trans hft) hl hl' ht z hz)
    exact hh.mono (mul_le_mul_of_nonneg_left hm (resPrice_nn hp hq resLoss_pos.le))
  · have hh := test_band (f:=f) h reg hI hf le_rfl (away_nn (h.P j))
      (fun _ hl hl' _ hg he z hz => a.off_column reg (hg.trans hf) he
        (hg.trans hft) hl hl' ht z hz)
    exact hh.mono (mul_le_mul_of_nonneg_left (hm.trans ((Wiener.proj_norm _ _).trans hft))
      (mul_nonneg (mul_nonneg awayLoss_pos.le (unitScale_pos hp hq).le) (decay_pos hp).le))

end KAM.III.Sharp
