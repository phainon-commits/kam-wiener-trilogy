import KAM.III.SharpMiddlePath

/-! A single bound for the entire path after the observed progression. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {h : SparsePairs hw}

def lateLoss := Slow.cost r*peakFactor*2^r

theorem lateLoss_pos : 0 < lateLoss := by
  have h₁ := prefixSingleFactor_pos (by norm_num [r] : 0 ≤ r) (by norm_num : (0:ℝ) < 1/128)
  have hc := peakFactor_pos
  unfold lateLoss Slow.cost
  positivity

theorem Stages.late_size (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hft : ‖f‖ ≤ t) (hl : stop (h.P j) ≤ L) :
    Mem (wide L) (Slow.band ω r 0 f (stop (h.P j)) L) ∧
      size (wide L) (Slow.band ω r 0 f (stop (h.P j)) L) ≤
        lateLoss*unitScale (h.P j) (h.Q j)*decay (h.P j)*t := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hc := peakFactor_pos
  have ha (i : ℕ) (hi : stop (h.P j) < i) (_ : i ≤ L) :
      ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω i m r ∧
        m^2*(i:ℝ)^(((0:ℕ):ℝ)-r) ≤ peakFactor*2^r*unitScale (h.P j) (h.Q j)*decay (h.P j) := by
    obtain ⟨m,hm,hu,he⟩ := late_prefix h j (stop_pos hp) a.stop_le hi.le
    refine ⟨m,hm,hu,?_⟩
    rw [Nat.cast_zero,zero_sub]
    refine he.trans ((mul_le_mul_of_nonneg_left (stop_decay hp) (by positivity)).trans_eq ?_)
    unfold unitScale
    ring
  have hh := wide_band h.data reg hl le_rfl hf (by decide : 0 ≤ 4)
    (by norm_num [r] : 0 ≤ r) ha
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hB : ‖proj L f‖-‖proj (stop (h.P j)) f‖ ≤ t :=
    (sub_le_self _ (norm_nonneg _)).trans ((Wiener.proj_norm _ _).trans hft)
  have hs := mul_le_mul_of_nonneg_left hB
    (mul_nonneg (mul_nonneg lateLoss_pos.le (unitScale_pos hp hq).le) (decay_pos hp).le)
  apply le_trans _ hs
  unfold lateLoss
  exact le_of_eq (by ring)

theorem Stages.late_eval (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hft : ‖f‖ ≤ t)
    (hl : stop (h.P j) ≤ L) (x : ℝ) :
    |(eval (Slow.band ω r 0 f (stop (h.P j)) L) x).re| ≤
        lateLoss*unitScale (h.P j) (h.Q j)*decay (h.P j)*t := by
  obtain ⟨hm,hb⟩ := a.late_size reg hf hft hl
  exact (Complex.abs_re_le_norm _).trans
    ((hm.eval_bound (by simp [wide]; positivity)).trans hb)

theorem real_split {I H : ℕ} (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (x : ℝ) :
    Shell.realLift (axis ω r 0 f) x-Shell.realLift (axis ω r 0 (proj I f)) x =
      (eval (Slow.band ω r 0 f H L) x).re + (eval (Slow.band ω r 0 f I H) x).re := by
  have hh (k : ℕ) : Mem 0 (axis ω r 0 (proj k f)) := by
    have hm := (finite_prefix reg hw h.data.out (Nat.succ_pos k)
      ((Wiener.proj_norm k f).trans hf) (proj_embed (Nat.le_succ _) _)).1.mem
    exact (hm.restrict (by positivity)).1
  have hz : |(x:ℂ).im| ≤ 0 := by simp
  rw [Slow.band,Slow.band,(hh L).eval_sub (hh H) hz,(hh H).eval_sub (hh I) hz,he,
    Complex.sub_re,Complex.sub_re,Shell.realLift,Shell.realLift]
  ring

end KAM.III.Sharp
