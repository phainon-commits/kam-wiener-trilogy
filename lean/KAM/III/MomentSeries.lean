import KAM.III.MomentAlgebra

/-! Convergence of majorized series and exponentials in a submultiplicative weight. -/
noncomputable section
namespace KAM.III.Moment
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux


variable {W V : ℤ → ℝ} {f g : Strip.Seq} {a b c ρ σ R U : ℝ} {d : ℕ}


variable {ι : Type*} {v : ι → Strip.Seq} {A : ι → ℝ}

theorem columns (h : ∀ i, Bound W (v i) (A i)) (hw : ∀ k, 0 < W k)
    (hs : Summable A) (k : ℤ) : Summable fun i => ‖v i k‖ := by
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_ (hs.div_const (W k))
  intro i
  exact (le_div_iff₀' (hw k)).mpr (((h i).mem.le_tsum k
    (fun j _ => mul_nonneg (hw j).le (norm_nonneg _))).trans (h i).le)

theorem series_bound (h : ∀ i, Bound W (v i) (A i)) (hw : ∀ k, 0 < W k)
    (hs : Summable A) (ha : ∑' i, A i ≤ a) : Bound W (series v) a := by
  let T := fun i k => W k * ‖v i k‖
  have hp i k : 0 ≤ T i k := mul_nonneg (hw k).le (norm_nonneg _)
  have hl : Summable fun i => ∑' k, T i k := Summable.of_nonneg_of_le
    (fun i => tsum_nonneg (hp i)) (fun i => (h i).le) hs
  have htot : Summable (fun p : ι × ℤ => T p.1 p.2) :=
    (summable_prod_of_nonneg (fun _ => hp _ _)).mpr ⟨fun i => (h i).mem,hl⟩
  have ht : Summable (fun p : ℤ × ι => T p.2 p.1) := htot.prod_symm
  have hc := ((summable_prod_of_nonneg (fun _ => hp _ _)).mp ht).2
  refine Bound.by_majorant hw hc ?_ ?_
  · intro k
    change W k * ‖∑' i, v i k‖ ≤ ∑' i, W k * ‖v i k‖
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm (columns h hw hs k)) (hw k).le
  · rw [← ht.tsum_prod]
    refine le_trans ((Equiv.prodComm ℤ ι).tsum_eq (fun p : ι × ℤ => T p.1 p.2)).le ?_
    rw [htot.tsum_prod]
    exact (hl.tsum_le_tsum (fun i => (h i).le) hs).trans ha

theorem Bound.pow (h : Bound W f a) (hw : Regular W) (n : ℕ) :
    Bound W (power f n) (a^n) := by
  induction n with
  | zero =>
    simpa only [hw.zero,norm_one,one_mul,pow_zero,power] using Bound.spike_bound W 0 1
  | succ n ih =>
    rw [power,pow_succ]
    exact ih.mul h hw

theorem Bound.exponential (h : Bound W f a) (hw : Regular W) :
    Bound W (expSeq f) (Real.exp a) := by
  have ht := NormedSpace.expSeries_div_hasSum_exp a
  rw [Real.exp_eq_exp_ℝ]
  refine series_bound ?_ hw.pos ht.summable ht.tsum_eq.le
  intro n
  have he := (h.pow hw n).scale hw.pos ((n.factorial:ℂ)⁻¹)
  rw [norm_inv,Complex.norm_natCast,inv_mul_eq_div] at he
  exact he

theorem Bound.term (h : Bound W f a) (hw : Regular W) (g : Strip.Seq) (k : ℤ) :
    Bound W (compTerm g f k) ((W k * ‖g k‖) * weight a k) := by
  have ht := ((h.scale hw.pos (mode k)).exponential hw)
  rw [norm_mode,mul_right_comm (2*Real.pi)] at ht
  exact (Bound.spike_bound W k (g k)).mul ht hw

theorem Bound.comp (h : Bound W f a) (hw : Regular W)
    (hg : Bound (fun k => W k * weight a k) g b) : Bound W (compose g f) b := by
  refine series_bound ?_ hw.pos hg.mem hg.le
  intro k
  rw [mul_right_comm]
  exact h.term hw g k

end KAM.III.Moment
