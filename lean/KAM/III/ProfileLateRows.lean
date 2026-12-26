import KAM.III.ProfileEnergy
import Mathlib.Analysis.Real.Pi.Bounds
import KAM.III.ProfileLinearLower

/-! The later convergent intervals in the sharp upper bound. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II

theorem cluster_row_coarse {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω) {q : ℕ}
    (hq : u.q ≤ q) (hQ : q < u.Q) :
    4*Real.pi^2*Strip.K ω r q ≤ 4*((u.q:ℝ)+(u.Q:ℝ))^2*(u.q:ℝ)^(-r) := by
  let A : ℝ := (u.q:ℝ)+(u.Q:ℝ)
  have hA : 0 < A := add_pos u.qpos u.Qpos
  have hq₀ : 0 < q := u.hq.trans hq
  have hc : 0 < chord ω q := chord_pos hw (by exact_mod_cast hq₀.ne')
  have hcx : 4/A ≤ chord ω q := by
    have hδ := u.best hq₀ hQ (round ((q:ℝ)*ω))
    have hbest : 1/A ≤ u.x := (div_le_iff₀ hA).mpr (by
      have h := u.x_lower
      change 1 < A*u.x at h
      rw [mul_comm]; exact h.le)
    exact ((show 4/A=4*(1/A) by ring).le.trans
      (mul_le_mul_of_nonneg_left (hbest.trans hδ) (by norm_num))).trans (chord_lower ω q)
  have hDiv : ((chord ω q)^2)⁻¹ ≤ (A/4)^2 := by
    have h := inv_anti₀ (sq_pos_of_pos (div_pos (by norm_num : (0:ℝ)<4) hA))
      (pow_le_pow_left₀ (by positivity) hcx 2)
    exact h.trans_eq (by field_simp [hA.ne'])
  have hPow := Real.rpow_le_rpow_of_nonpos u.qpos (Nat.cast_le.mpr hq) (by norm_num [r] : -r≤0)
  have hh := mul_le_mul hPow hDiv (inv_nonneg.mpr (sq_nonneg _))
    (Real.rpow_nonneg u.qpos.le _)
  have hπ : 4*Real.pi^2 ≤ 64 := by nlinarith [Real.pi_pos,Real.pi_lt_four]
  unfold Strip.K
  rw [div_eq_mul_inv]
  calc
    _ ≤ (4*Real.pi^2)*((u.q:ℝ)^(-r)*(A/4)^2) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ ≤ 64*((u.q:ℝ)^(-r)*(A/4)^2) := mul_le_mul_of_nonneg_right hπ (by positivity)
    _ = _ := by unfold A; ring

theorem late_ordinary_cluster_row {ω Q : ℝ} (hw : Irrational ω) (u : CF.Pair ω) {q : ℕ}
    (hQ : 0 < Q) (hq₀ : 2*Q ≤ (u.q:ℝ)) (hord : (u.Q:ℝ) ≤ 2*(u.q:ℝ))
    (hq : u.q ≤ q) (hq' : q < u.Q) :
    4*Real.pi^2*Strip.K ω r q ≤ W*Q^(2-r) := by
  have hOrd : (u.q:ℝ)+(u.Q:ℝ) ≤ 3*(u.q:ℝ) := by linarith
  have hQpow : (u.q:ℝ)^(2-r) ≤ (1/8:ℝ)*Q^(2-r) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0 < 2*Q) hq₀
      (by norm_num [r])).trans ?_
    rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hQ.le]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2)
      (by norm_num [r] : 2-r≤ -3)).trans_eq ?_
    rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.rpow_ofNat]
    norm_num
  calc
    _ ≤ 4*((u.q:ℝ)+(u.Q:ℝ))^2*(u.q:ℝ)^(-r) := cluster_row_coarse hw u hq hq'
    _ ≤ 4*(3*(u.q:ℝ))^2*(u.q:ℝ)^(-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hOrd 2) (by norm_num)) (by positivity)
    _ = 36*(u.q:ℝ)^(2-r) := by
      rw [mul_pow,show (3:ℝ)^2=9 by norm_num,← mul_assoc,show (4:ℝ)*9=36 by norm_num,
        mul_assoc,← Real.rpow_two (u.q:ℝ),← Real.rpow_add u.qpos]
      rw [sub_eq_add_neg]

    _ ≤ (36*(1/8):ℝ)*Q^(2-r) := (mul_le_mul_of_nonneg_left hQpow (by norm_num)).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (36*(1/8):ℝ)≤6.85).trans peak_lower)
      (by positivity)

theorem delayed_jump_cluster_row {ω Q U : ℝ} (hw : Irrational ω) (u : CF.Pair ω) {q : ℕ}
    (_hQ : 0 < Q) (hU : 0 < U) (hq₀ : U ≤ (u.q:ℝ)) (h₁₀ : 10 ≤ (u.q:ℝ))
    (hjump : (u.Q:ℝ) ≤ (u.q:ℝ)^2+(u.q:ℝ))
    (hdelay : U^(4-r) ≤ Q^(2-r)) (hq : u.q ≤ q) (hq' : q < u.Q) :
    4*Real.pi^2*Strip.K ω r q ≤ W*Q^(2-r) := by
  have hSum : (u.q:ℝ)+(u.Q:ℝ) ≤ (6/5:ℝ)*(u.q:ℝ)^2 := by
    have H := mul_le_mul_of_nonneg_right h₁₀ u.qpos.le
    nlinarith only [hjump,H]
  calc
    _ ≤ 4*((u.q:ℝ)+(u.Q:ℝ))^2*(u.q:ℝ)^(-r) := cluster_row_coarse hw u hq hq'
    _ ≤ 4*((6/5:ℝ)*(u.q:ℝ)^2)^2*(u.q:ℝ)^(-r) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) hSum 2) (by norm_num)) (by positivity)
    _ = (144/25:ℝ)*(u.q:ℝ)^(4-r) := by
      rw [show 4*((6/5:ℝ)*(u.q:ℝ)^2)^2=(144/25:ℝ)*(u.q:ℝ)^4 by ring,mul_assoc,
        ← Real.rpow_natCast (u.q:ℝ) 4,← Real.rpow_add u.qpos]
      rw [sub_eq_add_neg,Nat.cast_ofNat]

    _ ≤ (144/25:ℝ)*Q^(2-r) := mul_le_mul_of_nonneg_left
      ((Real.rpow_le_rpow_of_nonpos hU hq₀ (by norm_num [r])).trans hdelay) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((by norm_num : (144/25:ℝ)≤6.85).trans peak_lower)
      (by positivity)

theorem sparse_ordinary_index {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    {j n : ℕ} (hl : h.index j+2 ≤ n) (hr : n < h.index (j+1)) :
    ∀ m, n ≠ h.index m ∧ n ≠ h.index m+1 := by
  intro m
  by_cases hm : m ≤ j
  · have H := h.index_mono hm
    omega
  · have H := h.index_mono (show j+1 ≤ m by omega)
    omega

theorem sparse_first_ordinary_rows {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j : ℕ) (hQ : 4 ≤ h.Q j) :
    CF.den hw (h.index j+3)=h.Q j+h.P j ∧
      CF.den hw (h.index j+4)=2*h.Q j+h.P j := by
  have hPQ : h.P j ≤ h.Q j := den_mono hw (Nat.le_succ _)
  have hsq : (h.Q j)^2 ≤ h.U (j+1) := by exact_mod_cast delayed_Q_squared h j
  have hU : 3*h.Q j < h.U (j+1) := by
    have H := Nat.mul_le_mul_right (h.Q j) hQ
    rw [← pow_two] at H
    omega
  have hn2 : h.index j+2 < h.index (j+1) := by
    by_contra! he
    have hden := den_mono hw he
    change h.U (j+1) ≤ h.Q j at hden
    omega
  have h₁ := h.ordinary (h.index j+2) (by omega) (sparse_ordinary_index h le_rfl hn2)
  rw [show h.index j+2-1=h.index j+1 by omega] at h₁
  change CF.den hw (h.index j+3)=h.Q j+h.P j at h₁
  have hn3 : h.index j+3 < h.index (j+1) := by
    by_contra! he
    have hden := den_mono hw he
    change h.U (j+1) ≤ CF.den hw (h.index j+3) at hden
    omega
  have h₂ := h.ordinary (h.index j+3) (by omega)
    (sparse_ordinary_index h (by omega) hn3)
  rw [show h.index j+3-1=h.index j+2 by omega] at h₂
  change CF.den hw (h.index j+4) = CF.den hw (h.index j+3)+h.Q j at h₂
  rw [h₁] at h₂
  exact ⟨h₁,by omega⟩

theorem sparse_late_cluster_rows {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (j q : ℕ) (hQ : 10 ≤ h.Q j) (hq : 2*h.Q j+h.P j ≤ q) :
    4*Real.pi^2*Strip.K ω r q ≤ W*(h.Q j:ℝ)^(2-r) := by
  have hQ₀ : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (SparsePairs.den_pos hw _)
  have h₁ := (sparse_first_ordinary_rows h j (by omega)).2
  obtain ⟨n,hn,hn'⟩ := CF.bracket hw (k:=q) (by omega)
  have hnl : h.index j+4 ≤ n := by
    by_contra! he
    have H := den_mono hw (show n+1 ≤ h.index j+4 by omega)
    omega
  let u := CF.pair hw n
  have h₁₀ : 10 ≤ (u.q:ℝ) := Nat.cast_le.mpr
    (hQ.trans (den_mono hw (show h.index j+2 ≤ n by omega)))
  by_cases hOrd : ∀ m, n ≠ h.index m ∧ n ≠ h.index m+1
  · have hu : 2*(h.Q j:ℝ) ≤ (u.q:ℝ) := by
      exact_mod_cast (show 2*h.Q j ≤ u.q from
        (by omega : 2*h.Q j ≤ CF.den hw (h.index j+4)).trans (den_mono hw hnl))
    exact late_ordinary_cluster_row hw u hQ₀ hu (h.ordinary_successor n (by omega) hOrd) hn hn'
  · have he : ∃ m, n=h.index m ∨ n=h.index m+1 := by
      by_contra hh
      exact hOrd (fun m => not_or.mp (not_exists.mp hh m))
    obtain ⟨m,hm|hm⟩ := he
    · have hjm : j+1 ≤ m := by
        by_contra! he
        have H := h.index_mono (show m≤j by omega)
        omega
      have hu : (h.U (j+1):ℝ) ≤ (u.q:ℝ) :=
        Nat.cast_le.mpr (den_mono hw ((h.index_mono hjm).trans_eq hm.symm))
      have hcap : (u.Q:ℝ) ≤ (u.q:ℝ)^2+(u.q:ℝ) := by
        have H : (h.V m:ℝ) ≤ h.U m := Nat.cast_le.mpr (den_mono hw (Nat.sub_le _ _))
        change (CF.den hw (n+1):ℝ) ≤ (CF.den hw n:ℝ)^2+(CF.den hw n:ℝ)
        rw [hm]
        change (h.P m:ℝ) ≤ (h.U m:ℝ)^2+(h.U m:ℝ)
        rw [h.P_eq,Nat.cast_add,Nat.cast_pow]
        exact add_le_add_right H _
      exact delayed_jump_cluster_row hw u hQ₀ (Nat.cast_pos.mpr (SparsePairs.den_pos hw _))
        hu h₁₀ hcap (h.delay_eq j) hn hn'
    · have hjm : j+1 ≤ m := by
        by_contra! he
        have H := h.index_mono (show m≤j by omega)
        omega
      have hu : (h.U (j+1):ℝ) ≤ (u.q:ℝ) :=
        Nat.cast_le.mpr (den_mono hw (by
          have H := h.index_mono hjm
          omega))
      have hcap : (u.Q:ℝ) ≤ (u.q:ℝ)^2+(u.q:ℝ) := by
        let p : ℝ := h.P m
        have hp : 1 ≤ p := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
        have hPow : p^(18/25:ℝ) ≤ p := by
          simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp
            (by norm_num : (18/25:ℝ) ≤ 1)
        have hFloor : (⌊p^(18/25:ℝ)⌋₊:ℝ) ≤ p := (Nat.floor_le (by positivity)).trans hPow
        have hUP : (h.U m:ℝ) ≤ p := Nat.cast_le.mpr (den_mono hw (Nat.le_succ _))
        change (CF.den hw (n+1):ℝ) ≤ (CF.den hw n:ℝ)^2+(CF.den hw n:ℝ)
        rw [hm]
        change (h.Q m:ℝ) ≤ p^2+p
        rw [h.Q_eq,Nat.cast_add,Nat.cast_mul]
        exact add_le_add ((mul_le_mul_of_nonneg_right hFloor
          (zero_le_one.trans hp)).trans_eq (by ring)) hUP
      exact delayed_jump_cluster_row hw u hQ₀ (Nat.cast_pos.mpr (SparsePairs.den_pos hw _))
        hu h₁₀ hcap (h.delay_eq j) hn hn'

end KAM.III.Profile
