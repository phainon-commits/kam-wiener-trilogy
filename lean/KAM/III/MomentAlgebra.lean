import KAM.III.FlowBands

/-! Upper bounds for weighted sums of absolute Fourier coefficients. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}


structure Regular (W : ℤ → ℝ) : Prop where
  pos : ∀ k, 0 < W k
  zero : W 0 = 1
  submul : ∀ i j, W (i+j) ≤ W i * W j

structure Bound (W : ℤ → ℝ) (f : Strip.Seq) (a : ℝ) : Prop where
  mem : Summable (fun k => W k * ‖f k‖)
  le : (∑' k, W k * ‖f k‖) ≤ a

theorem Bound.nn (h : Bound W f a) (hw : ∀ k, 0 < W k) : 0 ≤ a :=
  (tsum_nonneg (fun k => mul_nonneg (hw k).le (norm_nonneg _))).trans h.le

theorem Bound.weaken (h : Bound W f a) (he : a ≤ b) : Bound W f b := ⟨h.mem,h.le.trans he⟩

theorem Bound.zero (W : ℤ → ℝ) : Bound W 0 0 := by
  constructor <;> simp

theorem Bound.by_majorant {A : ℤ → ℝ} (hw : ∀ k, 0 < W k) (h : Summable A)
    (he : ∀ k, W k * ‖f k‖ ≤ A k) (ha : ∑' k, A k ≤ a) : Bound W f a := by
  have ht := Summable.of_nonneg_of_le (fun k => mul_nonneg (hw k).le (norm_nonneg _)) he h
  exact ⟨ht,(ht.tsum_le_tsum he h).trans ha⟩

theorem Bound.compare (h : Bound W f a) (hv : ∀ k, 0 < V k) (hc : 0 ≤ c)
    (he : ∀ k, V k * ‖g k‖ ≤ c * (W k * ‖f k‖)) :
    Bound V g (c*a) :=
  Bound.by_majorant hv (h.mem.mul_left c) he (by rw [tsum_mul_left]; exact mul_le_mul_of_nonneg_left h.le hc)

theorem Bound.mono (h : Bound W f a) (hv : ∀ k, 0 < V k)
    (he : ∀ k, V k ≤ W k) : Bound V f a :=
  Bound.by_majorant hv h.mem (fun k => mul_le_mul_of_nonneg_right (he k) (norm_nonneg _)) h.le

theorem Bound.project (h : Bound W f a) (hw : ∀ k, 0 < W k) (S : Set ℤ) :
    Bound W (S.indicator f) a := by
  classical
  refine Bound.by_majorant hw h.mem ?_ h.le
  intro i
  refine mul_le_mul_of_nonneg_left ?_ (hw i).le
  by_cases hi : i ∈ S <;> simp [hi]

theorem Bound.add (h : Bound W f a) (hg : Bound W g b) (hw : ∀ k, 0 < W k) :
    Bound W (f+g) (a+b) := by
  refine Bound.by_majorant hw (h.mem.add hg.mem) ?_ ?_
  · intro k
    rw [Pi.add_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_add_le ..) (hw k).le
  · rw [h.mem.tsum_add hg.mem]
    exact add_le_add h.le hg.le

theorem Bound.sub (h : Bound W f a) (hg : Bound W g b) (hw : ∀ k, 0 < W k) :
    Bound W (f-g) (a+b) := by
  refine Bound.by_majorant hw (h.mem.add hg.mem) ?_ ?_
  · intro k
    rw [Pi.sub_apply,← mul_add]
    exact mul_le_mul_of_nonneg_left (norm_sub_le ..) (hw k).le
  · rw [h.mem.tsum_add hg.mem]
    exact add_le_add h.le hg.le

theorem Bound.scale (h : Bound W f a) (hw : ∀ k, 0 < W k) (z : ℂ) :
    Bound W (z • f) (‖z‖ * a) := by
  refine h.compare hw (norm_nonneg _) ?_
  intro k
  rw [Pi.smul_apply,norm_smul,mul_left_comm]

theorem Bound.translate (h : Bound W f a) (hw : ∀ k, 0 < W k) (t : ℝ) :
    Bound W (Strip.translate t f) a := by
  refine Bound.by_majorant hw h.mem ?_ h.le
  intro k
  rw [Strip.translate,norm_mul,wave_real,one_mul]

theorem Bound.mul (h : Bound W f a) (hg : Bound W g b) (hw : Regular W) :
    Bound W (conv f g) (a*b) := by
  have ht := weighted_conv hw.pos hw.submul h.mem hg.mem
  exact ⟨ht.2.1,ht.2.2.trans (mul_le_mul h.le hg.le
    (tsum_nonneg (fun k => mul_nonneg (hw.pos k).le (norm_nonneg _))) (h.nn hw.pos))⟩

theorem Bound.spike_bound (W : ℤ → ℝ) (k : ℤ) (z : ℂ) : Bound W (spike k z) (W k*‖z‖) :=
  ⟨summable_spike W k z,(sum_spike W k z).le⟩

theorem strip (h : Mem ρ f) (ha : size ρ f ≤ a) : Bound (weight ρ) f a := ⟨h.summable,ha⟩
theorem unstrip (h : Bound (weight ρ) f a) : Mem ρ f ∧ size ρ f ≤ a := ⟨h.mem,h.le⟩

end KAM.III.Moment
