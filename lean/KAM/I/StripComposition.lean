import KAM.I.StripExponential

/-! Analytic composition by an additive perturbation of the identity. -/
noncomputable section
namespace KAM.I.Strip

def compTerm (f u : Seq) (k : ℤ) : Seq :=
  conv (spike k (f k)) (expSeq (mode k • u))

def compose (f u : Seq) : Seq := series (compTerm f u)

variable {ρ : ℝ} {u f : Seq}

theorem mem_spike (ρ : ℝ) (k : ℤ) (a : ℂ) : Mem ρ (spike k a) :=
  summable_spike _ _ _

theorem size_spike (ρ : ℝ) (k : ℤ) (a : ℂ) : size ρ (spike k a) = weight ρ k * ‖a‖ :=
  sum_spike _ _ _

theorem Mem.comp_term (hu : Mem ρ u) (hρ : 0 ≤ ρ) (f : Seq) (k : ℤ) :
    Mem ρ (compTerm f u k) ∧ size ρ (compTerm f u k) ≤ mass (ρ + size ρ u) f k := by
  obtain ⟨hm, hs⟩ := hu.scale (mode k)
  obtain ⟨he, hb⟩ := hm.exp_bound hρ
  obtain ⟨hc, hd⟩ := (mem_spike ρ k (f k)).product he hρ
  refine ⟨hc, (hd.trans (mul_le_mul_of_nonneg_left hb (size_nonneg _ _))).trans_eq ?_⟩
  rw [size_spike, hs, norm_mode, mass, weight_split]
  have hx : Real.exp (2 * Real.pi * |(k:ℝ)| * size ρ u) = weight (size ρ u) k := by
    unfold weight
    rw [mul_right_comm]
  rw [hx, mul_right_comm]

theorem compose_bound (hu : Mem ρ u) (hρ : 0 ≤ ρ) (hf : Mem (ρ + size ρ u) f) :
    Mem ρ (compose f u) ∧ size ρ (compose f u) ≤ size (ρ + size ρ u) f := by
  have hb := fun k => (hu.comp_term hρ f k).2
  have hs := Summable.of_nonneg_of_le (fun k => size_nonneg ρ (compTerm f u k)) hb hf.summable
  have h := series_bound (fun k => (hu.comp_term hρ f k).1) hs
  exact ⟨h.1, h.2.trans (hs.tsum_le_tsum hb hf.summable)⟩

theorem eval_compose (hu : Mem ρ u) (hf : Mem (ρ + size ρ u) f)
    {z : ℂ} (hz : |z.im| ≤ ρ) : eval (compose f u) z = eval f (z + eval u z) := by
  have hρ := (abs_nonneg _).trans hz
  have hs := Summable.of_nonneg_of_le (fun k => size_nonneg ρ (compTerm f u k))
    (fun k => (hu.comp_term hρ f k).2) hf.summable
  rw [compose, eval_series (fun k => (hu.comp_term hρ f k).1) hs hz]
  unfold eval
  apply tsum_congr
  intro k
  change eval (compTerm f u k) z = f k * wave k (z + eval u z)
  have hm := (hu.scale (mode k)).1
  rw [compTerm, (mem_spike ρ k (f k)).eval_conv (hm.exp_bound hρ).1 hz,
    eval_spike, hm.eval_exp hz, eval_scale, wave_translate, mul_assoc]
  rfl

end KAM.I.Strip
