import KAM.II.CentralAnchor

/-! Summing the nonselected rows without a logarithm. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def neighborFactor (r s : ℝ) := otherCost r s ((centralFactor r s)^2)
def broadFactor (r s : ℝ) := 2*neighborFactor r s*(2+centralFactor r s)
def peakFactor (r s : ℝ) := 2^⌈r⌉₊*centralFactor r s+broadFactor r s

theorem neighborFactor_pos (r s : ℝ) : 0 < neighborFactor r s :=
  otherCost_pos _ _ (sq_nonneg _)

theorem broadFactor_pos (r s : ℝ) : 0 < broadFactor r s := by
  have := neighborFactor_pos r s
  have := centralFactor_pos r s
  unfold broadFactor
  positivity

theorem peakFactor_pos (r s : ℝ) : 0 < peakFactor r s := by
  have := broadFactor_pos r s
  have := centralFactor_pos r s
  unfold peakFactor
  positivity

variable {ω τ γ r s U b : ℝ} {N L a : ℕ} {w : Window ω N} {f g : Strip.Seq}

theorem Anchor.others (ha : Anchor ω r s N L a f) (hl : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (hf : Localized L U f)
    (hU : 0 ≤ U) (hb : 0 ≤ b) {v : ℕ → ℝ}
    (hv : ∀ i ∈ (centralBand L).erase a, 0 ≤ v i ∧ v i ≤ 1 ∧ v i ≤ b)
    (hd : ∀ i ∈ (centralBand L).erase a, |(i:ℝ)-L| * v i ≤ 2*U*L) :
    (∑ i ∈ (centralBand L).erase a, centralWeight ω r s N L i*v i) ≤
      neighborFactor r s*w.xi (r-s) L*b+broadFactor r s*U := by
  have h₁ := neighborFactor_pos r s
  have h₂ := centralFactor_pos r s
  have h₃ := hl.xi_pos h
  have hx := hl.pos
  have hu (i) (hi : i ∈ (centralBand L).erase a) :
      (distanceIndex a i:ℝ)*v i ≤ (2+centralFactor r s)*U*L := by
    rw [distance_cast]
    have he : |(i:ℝ)-a| ≤ |(i:ℝ)-L|+|(a:ℝ)-L| := by
      rw [abs_sub_comm (a:ℝ)]
      exact abs_sub_le _ _ _
    refine (mul_le_mul_of_nonneg_right he (hv i hi).1).trans ?_
    rw [add_mul]
    linarith only [hd i hi,
      (mul_le_of_le_one_right (abs_nonneg ((a:ℝ)-L)) (hv i hi).2.1).trans (ha.center hf)]
  have hm (m : ℕ) (_ : 0 < m) := hl.neighbors h ha.mem (sq_nonneg _) ha.weight m
  refine (Abel.by_distance hl.nat (mul_nonneg h₁.le h₃.le)
    (div_nonneg h₁.le (sq_nonneg _)) hb (by positivity)
    (fun i _ => weight_nonneg h N L i) (fun _ hi => neighbor_range ha.mem hi) hm
    (fun i hi => (hv i hi).2.2) hu).trans_eq ?_
  unfold broadFactor
  field_simp

theorem Anchor.rest (ha : Anchor ω r s N L a f) (hl : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (hf : Localized L U f) (hU : 0 ≤ U) (pf : Phase f) :
    (∑ i ∈ (centralBand L).erase a, centralWeight ω r s N L i*‖f i‖) ≤
      neighborFactor r s*w.xi (r-s) L*Real.sqrt (1-‖f a‖^2)+broadFactor r s*U := by
  refine ha.others hl h hf hU (Real.sqrt_nonneg _)
    (fun i hi => ⟨norm_nonneg _,pf.coeff i,pf.rest _ ha.mem hi⟩) ?_
  intro i hi
  exact (hf i (Finset.mem_erase.mp hi).2).trans (by linarith [mul_nonneg hU hl.pos.le])

end KAM.II
