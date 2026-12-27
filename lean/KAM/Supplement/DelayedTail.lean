import KAM.Supplement.DelayedConvergents
import KAM.III.ProfileLowRows

/-! The quadratic successor contributes its exact leading coefficient to every later row. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.I.Strip KAM.II KAM.III.Profile Filter

def delayedTailFactor (Q : ℝ) : ℝ :=
  ((1+2/Q)/(1-3/Q^2))^2

theorem sharp_delayed_jump_row {ω Q U : ℝ} (u : CF.Pair ω)
    {i : ℕ} (hQ : 10 ≤ Q) (hU : 0 < U) (hbase : Q ≤ (u.q:ℝ))
    (hUq : U ≤ (u.q:ℝ)) (hjump : (u.Q:ℝ) ≤ (u.q:ℝ)^2+(u.q:ℝ))
    (hi : u.q ≤ i) (hi' : i < u.Q) :
    4*Real.pi^2*Strip.K ω r i ≤ U^(4-r)*delayedTailFactor Q := by
  let q : ℝ := u.q
  let N : ℝ := u.Q
  let a := 1-3/Q^2
  let b := 1+2/Q
  let L := 2*Real.pi*a/(q^2*b)
  have hQ₀ : 0 < Q := by linarith
  have hq₀ : 0 < q := u.qpos
  have hN₀ : 0 < N := u.Qpos
  have ha : 0 < a := by
    dsimp [a]
    have hsq : (100:ℝ) ≤ Q^2 := by
      simpa only [show (10:ℝ)^2=100 by norm_num] using pow_le_pow_left₀ (by norm_num) hQ 2
    have hh : 3/Q^2 ≤ 3/100 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hsq
    linarith
  have hb : 0 < b := by dsimp [b]; positivity
  have hL : 0 < L := by dsimp [L]; positivity
  have hstrict : u.q < u.Q := hi.trans_lt hi'
  have hxhi : u.x ≤ 1/Q := by
    have hxhi' : u.x ≤ 1/N := (le_div_iff₀ hN₀).2 (by rw [mul_comm]; exact u.x_upper.le)
    exact hxhi'.trans (div_le_div_of_nonneg_left zero_le_one hQ₀
      (hbase.trans (Nat.cast_le.mpr u.hQ)))
  have hxlo : 1/(q+N) ≤ u.x := (div_le_iff₀ (add_pos hq₀ hN₀)).2
    (by rw [mul_comm]; exact u.x_lower.le)
  have hden : q+N ≤ q^2*b := by
    have hqQ : q ≤ q^2/Q := (le_div_iff₀ hQ₀).2 (by
      nlinarith only [mul_le_mul_of_nonneg_left hbase hq₀.le])
    have he : q^2*b = q^2+2*(q^2/Q) := by unfold b; ring
    rw [he]
    change N ≤ q^2+q at hjump
    linarith only [hjump,hqQ]
  have hxlo' : 1/(q^2*b) ≤ u.x :=
    (div_le_div_of_nonneg_left zero_le_one (add_pos hq₀ hN₀) hden).trans hxlo
  have hs : a ≤ 1-3*u.x^2 := by
    have h := pow_le_pow_left₀ u.xp.le hxhi 2
    rw [div_pow,one_pow] at h
    dsimp [a]
    rw [← mul_one_div]
    linarith only [h]
  have hch : L ≤ chord ω u.q := by
    have h := chord_sine_lower ω (u.q:ℤ)
    rw [u.err_eq hstrict] at h
    refine le_trans ?_ h
    have ht := mul_le_mul_of_nonneg_left (mul_le_mul hxlo' hs ha.le u.xp.le)
      (show 0 ≤ 2*Real.pi by positivity)
    calc
      L = (2*Real.pi)*((1/(q^2*b))*a) := by unfold L; ring
      _ ≤ (2*Real.pi)*(u.x*(1-3*u.x^2)) := ht
      _ = _ := by ring
  have hch' : L ≤ chord ω i := hch.trans (u.chord_best hstrict (u.hq.trans hi) hi')
  have hinv := inv_anti₀ (sq_pos_of_pos hL) (pow_le_pow_left₀ hL.le hch' 2)
  have hpow : (i:ℝ)^(-r) ≤ q^(-r) :=
    Real.rpow_le_rpow_of_nonpos hq₀ (Nat.cast_le.mpr hi) (by norm_num [r])
  have hU' : q^(4-r) ≤ U^(4-r) := Real.rpow_le_rpow_of_nonpos hU hUq (by norm_num [r])
  unfold Strip.K
  rw [div_eq_mul_inv]
  calc
    _ ≤ 4*Real.pi^2*(q^(-r)*(L^2)⁻¹) := mul_le_mul_of_nonneg_left
      (mul_le_mul hpow hinv (by positivity) (by positivity)) (by positivity)
    _ = q^(4-r)*delayedTailFactor Q := by
      rw [show 4-r=4+(-r) by ring,Real.rpow_add hq₀,Real.rpow_ofNat]
      change 4*Real.pi^2*(q^(-r)*((2*Real.pi*a/(q^2*b))^2)⁻¹) =
        q^4*q^(-r)*(b/a)^2
      field_simp [Real.pi_ne_zero,ha.ne',hb.ne',hq₀.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hU' (by unfold delayedTailFactor; positivity)


theorem delayed_late_cluster_rows {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (j q : ℕ) (hQ : 10 ≤ h.Q j) (hq : 2*h.Q j+h.P j ≤ q) :
    4*Real.pi^2*Strip.K ω r q ≤ max (W*(h.Q j:ℝ)^(2-r))
      ((h.U (j+1):ℝ)^(4-r)*delayedTailFactor (h.Q j)) := by
  have hQ₀ : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hj0 := h.index_mono (Nat.zero_le j)
  have h₁ := (sparse_first_ordinary_rows h j (by omega)).2
  obtain ⟨n,hn,hn'⟩ := CF.bracket hw (k:=q) (by omega)
  have hnl : h.index j+4 ≤ n := by
    by_contra! he
    have H := den_mono hw (show n+1 ≤ h.index j+4 by omega)
    omega
  let u := CF.pair hw n
  have hBase : (h.Q j:ℝ) ≤ (u.q:ℝ) :=
    Nat.cast_le.mpr (den_mono hw (show h.index j+2 ≤ n by omega))
  by_cases hOrd : ∀ m, n ≠ h.index m ∧ n ≠ h.index m+1
  · have hu : 2*(h.Q j:ℝ) ≤ (u.q:ℝ) := by
      exact_mod_cast (show 2*h.Q j ≤ u.q from
        (by omega : 2*h.Q j ≤ CF.den hw (h.index j+4)).trans (den_mono hw hnl))
    have hord := h.ordinary n (by omega) hOrd
    have hcap : (u.Q:ℝ) ≤ 2*(u.q:ℝ) := by
      change (CF.den hw (n+1):ℝ) ≤ 2*(CF.den hw n:ℝ)
      rw [hord,Nat.cast_add]
      have hPrev : (CF.den hw (n-1):ℝ) ≤ CF.den hw n :=
        Nat.cast_le.mpr (den_mono hw (Nat.sub_le n 1))
      linarith only [hPrev]
    exact (late_ordinary_cluster_row hw u hQ₀ hu hcap hn hn').trans (le_max_left _ _)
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
      exact (sharp_delayed_jump_row u (Nat.cast_le.mpr hQ)
        (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) hBase hu hcap hn hn').trans (le_max_right _ _)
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
        have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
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
      exact (sharp_delayed_jump_row u (Nat.cast_le.mpr hQ)
        (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) hBase hu hcap hn hn').trans (le_max_right _ _)

end KAM.III.ReadyPairs
