import KAM.III.ProfileClusterMain
import KAM.III.PairDivisors

/-! The rounded P-lattice test for the linear leading constant. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset

theorem inverse_power_rounding {x s : ℝ} (hx : 1 ≤ x) (hs : x ≤ 1+s) :
    1-8*s ≤ x^(-r-2) := by
  have hx₀ := zero_lt_one.trans_le hx
  let y := x⁻¹
  have hy : 0 ≤ y := inv_nonneg.mpr hx₀.le
  have hy₁ : y ≤ 1 := inv_le_one_of_one_le₀ hx
  have hsy : 1-y ≤ s := by
    have h := (div_le_iff₀ hx₀).mpr (show x-1 ≤ s*x by
      have hs₀ : 0 ≤ s := by linarith
      nlinarith only [hs,mul_le_mul_of_nonneg_left hx hs₀])
    rw [show (x-1)/x=1-y by unfold y; field_simp [hx₀.ne']] at h
    exact h
  have hpow (n : ℕ) : 1-y^n ≤ (n:ℝ)*(1-y) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hm := mul_le_mul_of_nonneg_right ((pow_le_one₀ hy hy₁ : y^n ≤ 1)) (sub_nonneg.mpr hy₁)
      rw [Nat.cast_succ,pow_succ]
      nlinarith only [ih,hm]
  have hL : 1-8*s ≤ y^8 := by
    have hh := hpow 8
    norm_num at hh
    linarith only [hh,hsy]
  refine hL.trans ?_
  unfold y
  rw [inv_pow,← Real.rpow_natCast x 8,← Real.rpow_neg hx₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hx (by norm_num [r])

theorem P_multiple_test_located {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j N : ℕ) :
    ∃ q : ℕ, N < q ∧ q ≤ N+1+h.P j ∧
      gain r (h.P j) (h.Q j) ((N:ℝ)+1)*(1-8*(h.P j:ℝ)/((N:ℝ)+1)) ≤
        4*Real.pi^2*Strip.K ω r q := by
  let u := CF.pair hw (h.index j+1)
  let k : ℝ := (N:ℝ)+1
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let n := ⌈k/P⌉₊
  let q := n*(h.P j)
  have hP : 0 < P := u.qpos
  have hQ : 0 < Q := u.Qpos
  have hk : 0 < k := by unfold k; positivity
  have hn₀ : 0 < k/P := div_pos hk hP
  have hnl : k/P ≤ (n:ℝ) := Nat.le_ceil _
  have hnu : (n:ℝ) < k/P+1 := Nat.ceil_lt_add_one hn₀.le
  have hq : (q:ℝ)=(n:ℝ)*P := by simp [q,P]
  have hqn : k ≤ (q:ℝ) := by rw [hq]; exact (div_le_iff₀ hP).mp hnl
  have hNq : N<q := by
    change (N:ℝ)+1 ≤ (q:ℝ) at hqn
    have : N+1 ≤ q := by exact_mod_cast hqn
    omega
  have hq₀ : 0 < (q:ℝ) := hk.trans_le hqn
  have hqn' : (q:ℝ) ≤ k+P := by
    have H := mul_le_mul_of_nonneg_right hnu.le hP.le
    rw [add_mul,div_mul_cancel₀ _ hP.ne',one_mul] at H
    rwa [hq]
  have hround : 1-8*(P/k) ≤ ((q:ℝ)/k)^(-r-2) :=
    inverse_power_rounding ((one_le_div hk).mpr hqn)
      ((div_le_iff₀ hk).mpr (by rw [add_mul,one_mul,div_mul_cancel₀ _ hk.ne']; exact hqn'))
  have he : (q:ℤ)=(n:ℤ)*(u.q:ℤ) := by norm_cast
  have hxc : err ω (u.q:ℤ) ≤ u.x := by
    refine (round_le ((u.q:ℝ)*ω) u.p).trans_eq ?_
    have H := congrArg abs u.left
    rwa [abs_mul,u.esign,one_mul,abs_of_pos u.xp] at H
  have hup : chord ω q ≤ (2*Real.pi)*(q:ℝ)/(P*Q) := by
    have hx : u.x ≤ 1/Q := (le_div_iff₀ hQ).mpr (by
      change u.x*(u.Q:ℝ) ≤ 1
      rw [mul_comm]; exact u.x_upper.le)
    calc
      _ ≤ (n:ℝ)*chord ω (u.q:ℤ) := by rw [he]; exact chord_mul ω n _
      _ ≤ (n:ℝ)*(2*Real.pi*u.x) :=
        mul_le_mul_of_nonneg_left ((chord_upper ω _).trans
          (mul_le_mul_of_nonneg_left hxc (by positivity))) (by positivity)
      _ ≤ (n:ℝ)*(2*Real.pi*(1/Q)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx (by positivity)) (by positivity)
      _ = _ := by rw [hq]; field_simp [hP.ne',hQ.ne']
  have hc : 0 < chord ω q := chord_pos hw (by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt hNq)))
  have hLower : gain r P Q (q:ℝ) ≤ 4*Real.pi^2*Strip.K ω r q := by
    unfold gain Strip.K
    rw [sub_eq_add_neg,Real.rpow_add hq₀,Real.rpow_neg hq₀.le (2:ℝ),Real.rpow_two]
    have hch := pow_le_pow_left₀ hc.le hup 2
    rw [← mul_div_assoc]
    apply (le_div_iff₀ (sq_pos_of_pos hc)).mpr
    have hs := mul_le_mul_of_nonneg_left hch
      (show 0 ≤ (P*Q)^2*((q:ℝ)^(-r)*((q:ℝ)^2)⁻¹) by positivity)
    refine hs.trans_eq ?_
    field_simp [hP.ne',hQ.ne',hq₀.ne']; ring
  have hGain : gain r P Q k*((q:ℝ)/k)^(-r-2)=gain r P Q (q:ℝ) := by
    unfold gain
    rw [Real.div_rpow hq₀.le hk.le]
    field_simp [ne_of_gt (Real.rpow_pos_of_pos hk (-r-2))]
  have hqCap : q ≤ N+1+h.P j := by
    change (q:ℝ) ≤ (N:ℝ)+1+(h.P j:ℝ) at hqn'
    exact_mod_cast hqn'
  exact ⟨q,hNq,hqCap,(mul_le_mul_of_nonneg_left (show 1-8*P/k ≤ ((q:ℝ)/k)^(-r-2) by
    simpa only [mul_div_assoc] using hround) (by unfold gain; positivity)).trans
    (hGain.le.trans hLower)⟩

theorem P_multiple_test {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw) (j N : ℕ) :
    ∃ q : ℕ, N < q ∧
      gain r (h.P j) (h.Q j) ((N:ℝ)+1)*(1-8*(h.P j:ℝ)/((N:ℝ)+1)) ≤
        4*Real.pi^2*Strip.K ω r q := by
  obtain ⟨q,hq,_,hval⟩ := P_multiple_test_located h j N
  exact ⟨q,hq,hval⟩

end KAM.III.Profile
