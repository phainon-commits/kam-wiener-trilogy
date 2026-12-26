import KAM.III.PairQuietSeven
import KAM.III.FlowBasic

/-! The nonzero lattice spectral gap gives the sharp powers for the second and third derivatives. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow
open Wiener (X proj)

theorem Realization.quiet_oscillation {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {f : X} {ξ : Seq} {K L : ℕ}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2*High.costD 0*‖f‖ ≤ 1/512)
    (hK : K=⌊High.H ((blocks j).P.curr:ℝ)⌋₊) (hKL : K ≤ L)
    (hL : (L:ℝ) ≤ High.M ((blocks j).P.curr:ℝ)) (hgood : Relative.Good ω f K L ξ) :
    let p := ((blocks j).P.curr:ℝ)
    let U := (blocks j).U.curr
    Control 5 U (reach L) (Lattice.oscillation U ξ) (oscillationCost*p^2*(U:ℝ)^(-r)*‖f‖) := by
  intro p U
  let V := (U:ℝ)
  let A := oscillationCost*p^2*V^(-r)
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hV : 0 < V := Nat.cast_pos.mpr hU
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hK' : 0 < K := hK.symm ▸ (High.natural_split hp).1
  have hx {N : ℕ} (hn : K ≤ N) (hnL : N ≤ L) {v : Seq} (hv : Relative.Good ω f K N v) :
      Control 5 U (reach L) (Lattice.oscillation U v) (A*(‖proj N f‖-‖proj K f‖)) := by
    induction N, hn using Nat.le_induction generalizing v with
    | base =>
      rw [hv.base_eq reg hw hf hK',sub_self,mul_zero]
      simpa [Lattice.oscillation] using Bound.zero (scaled 5 U (reach L))
    | succ n hn ih =>
      have hnk := hK'.trans_le hn
      have hn' := (Nat.le_succ n).trans hnL
      have hN := (Nat.cast_le.mpr hnL).trans hL
      obtain ⟨w,hw',_⟩ := h.good_prefix reg j hf hs hK hn ((Nat.cast_le.mpr (Nat.le_succ n)).trans hN)
      obtain ⟨hmem,hcost⟩ := h.change reg j hf hK' hn hN hv hw'
      have hr : reach L+c₁/((n+1:ℕ):ℝ) ≤ Slow.width (n+1) := by
        change reach L+reach (n+1) ≤ _
        have hh := reach_anti (Nat.succ_pos n) hnL
        have hh' := radius_eq (n+1)
        have hρ := radius_le (Nat.succ_pos n)
        linarith only [hh,hh',hρ,reach_pos (Nat.succ_pos n)]
      have ht : 0 < ((n+1:ℕ):ℝ) := Nat.cast_pos.mpr (Nat.succ_pos n)
      have hg := high_price hU ht c₁_pos (by norm_num [r] : ((5:ℕ):ℝ) ≤ r) hr hmem hcost
      have he : loss 5 r c₁ * (((n+1:ℕ):ℝ)/V)^r *
          (2*(High.costD 0*p^2*((n+1:ℕ):ℝ)^(-r)*(‖proj (n+1) f‖-‖proj n f‖))) =
          A*(‖proj (n+1) f‖-‖proj n f‖) := by
        unfold A oscillationCost movement
        rw [← ratio_cancel hV ht]
        ring
      have hh := (hg.weaken (le_of_eq he)).add (ih hn' hw') (scaled_pos hV)
      rw [← oscillation_diff,sub_add_cancel] at hh
      exact hh.weaken (le_of_eq (by ring))
  have hA : 0 ≤ A := by unfold A; have := oscillationCost_pos; positivity
  exact (hx hKL le_rfl hgood).weaken (mul_le_mul_of_nonneg_left
    ((sub_le_self _ (norm_nonneg _)).trans (Wiener.proj_norm _ _)) hA)

theorem Realization.quiet_basic_jets {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) {f : X} {ξ : Seq} {K L n : ℕ}
    (hf : ‖f‖ ≤ Shell.small 2 C r) (hs : 2*High.costD 0*‖f‖ ≤ 1/512)
    (hK : K=⌊High.H ((blocks j).P.curr:ℝ)⌋₊) (hKL : K ≤ L)
    (hL : (L:ℝ) ≤ High.M ((blocks j).P.curr:ℝ)) (hgood : Relative.Good ω f K L ξ)
    (hn : 2 ≤ n) (hn' : n ≤ 5) (x : ℝ) :
    let p := ((blocks j).P.curr:ℝ)
    let U := (blocks j).U.curr
    |evalJet (keep U ξ) n x| ≤ (4*(2*Real.pi)^n*oscillationCost)*‖f‖*p^(((n:ℝ)-r+4)/2) := by
  intro p U
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hV : 0 < (U:ℝ) := Nat.cast_pos.mpr hU
  have hK' : 0 < K := hK.symm ▸ (High.natural_split hp).1
  have hpU : p ≤ 2*(U:ℝ)^2 := by
    have hu := (blocks j).U_valid.2
    have hh := Nat.le_mul_of_pos_left (blocks j).U.curr (show 0 < (blocks j).U.curr from hU)
    unfold p U
    exact_mod_cast (show (blocks j).P.curr ≤ 2*(blocks j).U.curr^2 by
      change (blocks j).U.curr*(blocks j).U.curr+(blocks j).U.prev ≤ _
      rw [pow_two]
      omega)
  have h := (h.quiet_oscillation reg j hf hs hK hKL hL hgood).fourier hV hn'
  rw [← jets_eq,ordinary_jet _ _ (by omega : 0 < n),jets_eq] at h
  exact (h.value_le (reach_pos (hK'.trans_le hKL)).le x).trans
    (sharp_jet_power hV (zero_lt_one.trans_le hp) (blocks j).P_ge_square hpU hn (norm_nonneg _))

end KAM.III.History
