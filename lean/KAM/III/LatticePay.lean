import KAM.III.LatticeWeights

/-! Pay the physical polynomial weight with strip width and each residue weight with one derivative. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

variable {R : ℝ} {W : ℤ → ℝ}

theorem step_envelope (hR : 0 < R) (d : ℕ) (k : ℤ) :
    Moment.step R k ^ d ≤ weight (d/R) k := by
  have h : Moment.step R k ≤ Real.exp (|(k:ℝ)|/R) := by
    rw [Moment.step,add_comm]; exact Real.add_one_le_exp _
  refine (pow_le_pow_left₀ (step_pos hR k).le h d).trans ?_
  rw [← Real.exp_nat_mul,weight,Real.exp_le_exp]
  calc
    _ = (d:ℝ)/R * |(k:ℝ)| := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity)
      (by linarith [Real.two_le_pi])) (abs_nonneg _)

theorem scale_envelope (hR : 0 < R) (hd : ρ + d/R + a ≤ σ) (k : ℤ) :
    scaled d R ρ k * weight a k ≤ weight σ k := by
  rw [scaled]
  refine le_trans ?_ (weight_mono hd k)
  rw [weight_split,weight_split ρ]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (step_envelope hR d k) (weight_pos ..).le) (weight_pos ..).le

theorem residue_pay (hu : 0 < U) (hq : 0 < q) (hw : ∀ k, 0 < W k)
    (hf : Bound W f a) (hd : Bound W (D f) b) :
    Bound (fun k => W k * residue U q k) f (a+b/q) := by
  refine Bound.by_majorant (fun k => mul_pos (hw k) (residue_pos hq U k))
    (hf.mem.add (hd.mem.div_const q)) ?_ ?_
  · intro k
    simp only [D, Coeff.diagonal_apply, norm_mul, residue]
    have hl : len U k ≤ ‖mode k‖ := (len_self hu _).trans (by
      rw [norm_mode]; exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.two_le_pi]))
    have h := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hl (norm_nonneg (f k))) (hw k).le
    refine le_trans (le_of_eq ?_) (add_le_add le_rfl (div_le_div_of_nonneg_right h hq.le))
    ring
  · rw [Summable.tsum_add hf.mem (hd.mem.div_const q),tsum_div_const]
    exact add_le_add hf.le (div_le_div_of_nonneg_right hd.le hq.le)

theorem residue_pair (hu : 0 < U) (hq : 0 < q) (hp : 0 < p) (hw : ∀ k, 0 < W k)
    (hf : Bound W f a) (hd : Bound W (D f) b) (he : Bound W (D (D f)) c) :
    Bound (fun k => W k * residue U q k * residue U p k) f (a+b/q+(b+c/q)/p) :=
  residue_pay hu hp (fun k => mul_pos (hw k) (residue_pos hq U k))
    (residue_pay hu hq hw hf hd) (residue_pay hu hq hw hd he)

theorem scale_comp (hR : 0 < R) (hr : 0 ≤ ρ) (hd : ρ + d/R + a ≤ σ)
    (hf : Bound (weight σ) f b) (hg : Control d R ρ g a) :
    Control d R ρ (compose f g) b :=
  hg.comp (scaled_good hR hr)
    (hf.mono (fun k => mul_pos (scaled_pos hR k) (weight_pos ..)) (scale_envelope hR hd))

theorem enriched_comp (hu : 0 < U) (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ ρ)
    {x : ℝ} (hx : ρ + d/(U:ℝ) + x ≤ σ) (hg : Control d U ρ g x)
    (hf : Bound (weight σ) f a) (hd : Bound (weight σ) (D f) b)
    (he : Bound (weight σ) (D (D f)) c) :
    Bound (enriched d U q p ρ) (compose f (keep U g)) (a+b/q+(b+c/q)/p) := by
  have H : Regular (enriched d U q p ρ) := enriched_good hu hq hp hr
  refine (keep_enriched hu hq hp hr hg).comp H
    ((residue_pair hu hq hp (weight_pos _) hf hd he).mono
      (fun k => mul_pos (H.pos k) (weight_pos ..)) ?_)
  intro k
  have hR : (0:ℝ) < U := by exact_mod_cast hu
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (scale_envelope hR hx k) (residue_pos hq _ _).le) (residue_pos hp _ _).le)
  unfold enriched hybrid
  ring

end KAM.III.Lattice
