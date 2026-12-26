import KAM.III.RationalLabels
import KAM.III.LedgerSignedScale

noncomputable section
namespace KAM.III
open Finset

theorem rational_weight_band {s : Finset ℚ} {R ρ c : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hden : ∀ q ∈ s, R ≤ (q.den:ℝ) ∧ (q.den:ℝ) ≤ 2*R)
    (hnear : ∀ q ∈ s, |(q:ℝ)-c| ≤ ρ) :
    (∑ q ∈ s, (q.den:ℝ)⁻¹) ≤ 2/R+8*R*ρ := by
  have H := rational_labels_count hR hρ (fun q hq => (hden q hq).2) hnear
  calc
    _ ≤ ∑ _ ∈ s, R⁻¹ := sum_le_sum (fun q hq => inv_anti₀ hR (hden q hq).1)
    _ ≤ (8*R^2*ρ+2)*R⁻¹ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right H (inv_nonneg.mpr hR.le)
    _ = _ := by field_simp [hR.ne']; ring

theorem rational_weight_dyadic {s : Finset ℚ} {R ρ c : ℝ}
    (hR : 0 < R) (hρ : 0 ≤ ρ)
    (hden : ∀ q ∈ s, R ≤ (q.den:ℝ))
    (hnear : ∀ q ∈ s, |(q:ℝ)-c| ≤ ρ) (n : ℕ) :
    (∑ q ∈ s.filter (fun q => (q.den:ℝ) < R*2^n), (q.den:ℝ)⁻¹) ≤
      4/R*(1-(1/2:ℝ)^n)+8*ρ*R*((2:ℝ)^n-1) := by
  classical
  induction n with
  | zero =>
    have he : s.filter (fun q => (q.den:ℝ) < R*2^0)=∅ := by
      exact filter_eq_empty_iff.mpr (fun q hq hq' => (not_lt_of_ge (hden q hq))
        (by simpa only [pow_zero,mul_one] using hq'))
    rw [he,sum_empty]
    simp
  | succ n ih =>
    let t := s.filter (fun q => (q.den:ℝ) < R*2^(n+1))
    let lo := fun q : ℚ => (q.den:ℝ) < R*2^n
    have hp : (0:ℝ) < 2^n := by positivity
    have ht : R*(2:ℝ)^n ≤ R*(2:ℝ)^(n+1) := by
      rw [pow_succ]
      nlinarith [mul_nonneg hR.le hp.le]
    have hlo : t.filter lo=s.filter lo := by ext q; simp only [mem_filter,t,lo]; grind
    have H := rational_weight_band (s := t.filter fun q => ¬ lo q) (R := R*2^n)
      (mul_pos hR hp) hρ (fun q hq => ?_) (fun q hq => hnear _ (mem_filter.mp (mem_filter.mp hq).1).1)
    · change (∑ q ∈ t, (q.den:ℝ)⁻¹) ≤ _
      rw [← sum_filter_add_sum_filter_not t lo,hlo]
      refine (add_le_add ih H).trans_eq ?_
      rw [pow_succ,pow_succ,div_eq_mul_inv (2:ℝ),mul_inv,show ((2:ℝ)^n)⁻¹ = (1/2:ℝ)^n by rw [← inv_pow,one_div]]
      ring
    · have q₁ := (mem_filter.mp hq).2
      have q₂ := (mem_filter.mp (mem_filter.mp hq).1).2
      rw [pow_succ] at q₂
      exact ⟨le_of_not_gt q₁, q₂.le.trans_eq (by ring)⟩

theorem rational_weight_large_den {s : Finset ℚ} {R D ρ c : ℝ}
    (hR : 0 < R) (hD : R ≤ D) (hρ : 0 ≤ ρ)
    (hden : ∀ q ∈ s, R ≤ (q.den:ℝ) ∧ (q.den:ℝ) ≤ D)
    (hnear : ∀ q ∈ s, |(q:ℝ)-c| ≤ ρ) :
    (∑ q ∈ s, (q.den:ℝ)⁻¹) ≤ 4/R+16*D*ρ := by
  have he : ∃ n : ℕ, D/R < (2:ℝ)^n := pow_unbounded_of_one_lt _ (by norm_num)
  let n := Nat.find he
  have hn : D/R < (2:ℝ)^n := Nat.find_spec he
  have hn₀ : n ≠ 0 := by
    intro H
    rw [H,pow_zero] at hn
    exact (not_lt_of_ge ((one_le_div hR).mpr hD)) hn
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hprev : (2:ℝ)^k ≤ D/R := le_of_not_gt (Nat.find_min he (show k < n by omega))
  have hN : R*(2:ℝ)^n ≤ 2*D := by
    rw [hk,pow_succ]
    have H := (le_div_iff₀ hR).mp hprev
    linarith only [show R*(2:ℝ)^k*2 ≤ 2*D by linarith only [H]]
  have hs : s.filter (fun q => (q.den:ℝ) < R*2^n)=s := by
    refine filter_true_of_mem (fun q hq => (hden q hq).2.trans_lt ?_)
    exact ((div_lt_iff₀ hR).mp hn).trans_eq (mul_comm _ _)
  have H := rational_weight_dyadic hR hρ (fun q hq => (hden q hq).1) hnear n
  rw [hs] at H
  have h₁ : 4/R*(1-(1/2:ℝ)^n) ≤ 4/R := by
    exact mul_le_of_le_one_right (by positivity) (by linarith [show 0 ≤ (1/2:ℝ)^n by positivity])
  have h₂ : 8*ρ*R*((2:ℝ)^n-1) ≤ 16*D*ρ := by
    have H := mul_le_mul_of_nonneg_left hN (show 0 ≤ 8*ρ by positivity)
    nlinarith only [H,mul_nonneg (show 0 ≤ 8*ρ by positivity) hR.le]
  exact H.trans (add_le_add h₁ h₂)

theorem lag_fiber_average {νs : Finset ℕ} (r : ℕ → ℚ) (a : ℕ → ℝ)
    {A : ℚ → ℝ} {D : ℕ} (hD : 0 < D)
    (hν : ∀ ν ∈ νs, 1 ≤ ν ∧ ν ≤ D ∧ (r ν).den ∣ ν)
    (hA : ∀ u ∈ νs.image r, 0 ≤ A u)
    (ha : ∀ ν ∈ νs, a ν ≤ A (r ν)) :
    (∑ ν ∈ νs, a ν)/(D:ℝ) ≤ ∑ q ∈ νs.image r, A q/(q.den:ℝ) := by
  classical
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hmaps (i : ℕ) (hi : i ∈ νs) : r i ∈ νs.image r := mem_image.mpr ⟨i,hi,rfl⟩
  rw [← sum_fiberwise_of_maps_to hmaps a,sum_div]
  refine sum_le_sum fun q hq => ?_
  let s := νs.filter (fun ν => r ν=q)
  have h : ∀ ν ∈ s, 1 ≤ ν ∧ ν ≤ D ∧ q.den ∣ ν := by
    intro ν hν'
    have H := hν ν (mem_filter.mp hν').1
    rwa [(mem_filter.mp hν').2] at H
  have hc := lag_multiple_count q.den_pos h
  have hSum : ∑ ν ∈ s, a ν ≤ (s.card:ℝ)*A q := by
    have HH := sum_le_sum (s := s) (g := fun _ => A q) (fun ν hν => by
      simpa only [(mem_filter.mp hν).2] using ha ν (mem_filter.mp hν).1)
    simpa only [sum_const,nsmul_eq_mul] using HH
  refine (div_le_div_of_nonneg_right hSum hDp.le).trans ?_
  exact ((div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hc (hA q hq)) hDp.le)).trans_eq
    (by field_simp [hDp.ne'])

theorem rational_large_lag_average {νs : Finset ℕ} (r : ℕ → ℚ) {D : ℕ} (hD : 0 < D)
    {R ρ c : ℝ} (hR : 0 < R) (hRD : R ≤ D) (hρ : 0 ≤ ρ)
    (hν : ∀ ν ∈ νs, 1 ≤ ν ∧ ν ≤ D ∧ (r ν).den ∣ ν)
    (hr : ∀ ν ∈ νs, R ≤ ((r ν).den:ℝ) ∧ |((r ν):ℝ)-c| ≤ ρ) :
    (νs.card:ℝ)/(D:ℝ) ≤ 4/R+16*(D:ℝ)*ρ := by
  classical
  have H := lag_fiber_average r (fun _ => 1) (A := fun _ => 1) hD hν
    (fun _ _ => zero_le_one) (fun _ _ => le_rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one,one_div] at H
  refine H.trans (rational_weight_large_den (c := c) hR hRD hρ (fun q hq => ?_) (fun q hq => ?_))
  · obtain ⟨ν,hν',rfl⟩ := mem_image.mp hq
    exact ⟨(hr ν hν').1,Nat.cast_le.mpr ((Nat.le_of_dvd (hν ν hν').1 (hν ν hν').2.2).trans (hν ν hν').2.1)⟩
  · obtain ⟨ν,hν',rfl⟩ := mem_image.mp hq
    exact (hr ν hν').2

end KAM.III
