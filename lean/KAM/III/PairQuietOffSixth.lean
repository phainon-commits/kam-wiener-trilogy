import KAM.III.PairQuietSixth

/-! The sixth off-lattice derivative charges the inverse symbol and only five source derivatives. -/
noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Flow

theorem quotient_card (U J : ℕ) (hU : 0 < U) (S : Finset ℤ)
    (hS : ∀ i ∈ S, i.natAbs ≤ J) :
    ((S.image fun i => i/(U:ℤ)).card:ℝ) ≤ 2*((J:ℝ)/U)+3 := by
  have hU' : (0:ℤ) < (U:ℤ) := by exact_mod_cast hU
  have hS' (i : ℤ) (hi : i ∈ S) : |i| ≤ (J:ℤ) := by
    rw [← Int.natCast_natAbs]
    exact_mod_cast hS i hi
  let Q := (J/U:ℕ)
  have hQ : (Q:ℤ)=(J:ℤ)/(U:ℤ) := by exact_mod_cast (rfl : Q=J/U)
  have hb (i : ℤ) (hi : i ∈ S) : i/(U:ℤ) ∈ Finset.Icc (-(Q:ℤ)-1) (Q:ℤ) := by
    obtain ⟨hl,hh⟩ := abs_le.mp (hS' i hi)
    have hq₁ : (Q:ℤ)*(U:ℤ) ≤ (J:ℤ) :=
      (Int.le_ediv_iff_mul_le hU').mp hQ.le
    have hq₂ : (J:ℤ) < ((Q:ℤ)+1)*(U:ℤ) :=
      (Int.ediv_lt_iff_lt_mul hU').mp (hQ.symm.trans_lt (by omega))
    refine Finset.mem_Icc.mpr ⟨(Int.le_ediv_iff_mul_le hU').2 ?_,?_⟩
    · have h : (-(Q:ℤ)-1)*(U:ℤ) = -(((Q:ℤ)+1)*(U:ℤ)) := by ring
      rw [h]
      omega
    · rw [hQ]
      have hq : i/(U:ℤ) < (J:ℤ)/(U:ℤ)+1 :=
        (Int.ediv_lt_iff_lt_mul hU').2 (hh.trans_lt (by simpa only [hQ] using hq₂))
      omega
  have hcount := Finset.card_le_card (show S.image (fun i => i/(U:ℤ)) ⊆
      Finset.Icc (-(Q:ℤ)-1) (Q:ℤ) from by
        intro j hj
        obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hj
        exact hb i hi)
  have hcard : (Finset.Icc (-(Q:ℤ)-1) (Q:ℤ)).card=2*Q+2 := by
    rw [Int.card_Icc]
    omega
  have hqR : (Q:ℝ) ≤ (J:ℝ)/U := (le_div_iff₀ (Nat.cast_pos.mpr hU)).2 (by exact_mod_cast Nat.div_mul_le_self J U)
  rw [hcard] at hcount
  exact (Nat.cast_le.mpr hcount).trans (by push_cast; linarith only [hqR])

theorem retained_derivative_bound {ω ρ A : ℝ} (u : CF.Pair ω) {J : ℕ}
    (hJ : (J:ℝ) ≤ (u.Q:ℝ)/2) (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2)
    (b : Bool) {f : Seq} (hf : Energy ρ f A) :
    let W := (retainedOff u.q J).indicator (D (inverse b ω f))
    Mem ρ W ∧ size ρ W ≤
      2*(2*Real.pi*J)*(2*(u.q:ℝ)*(2*Real.pi))*Real.sqrt (2*((J:ℝ)/u.q)+3)*A := by
  let H := 2*Real.pi*J
  let C := 2*(u.q:ℝ)*(2*Real.pi)*Real.sqrt (2*((J:ℝ)/u.q)+3)
  let V := H*C
  let W := (retainedOff u.q J).indicator (D (inverse b ω f))
  have hU : 0 < u.q := by exact_mod_cast u.qpos
  have hC : 0 ≤ C := by unfold C; positivity
  have hV : 0 ≤ V := by unfold V H; positivity
  have ha (S : Finset ℤ) (hs : ∀ i ∈ S, i ∈ retainedOff u.q J) :
      ∑ i ∈ S, (H*(chord ω i)⁻¹)^2 ≤ V^2 := by
    simp_rw [mul_pow]
    rw [← Finset.mul_sum]
    have h₀ := off_lattice_energy u S
      (fun i hi => ⟨(hs i hi).1,(by
        rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        exact (Nat.cast_le.mpr (hs i hi).2).trans hJ)⟩) hQ
    have hb := quotient_card u.q J hU S (fun _ hi => (hs _ hi).2)
    have h₁ := h₀.trans (mul_le_mul_of_nonneg_right hb (by positivity))
    have h₂ := mul_le_mul_of_nonneg_left h₁ (sq_nonneg H)
    refine h₂.trans_eq ?_
    unfold V C
    have hnn : 0 ≤ 2*((J:ℝ)/u.q)+3 := by positivity
    simp only [mul_pow,Real.sq_sqrt hnn]
    ring
  have hh := hf.of_bound (σ:=0) (S:=retainedOff u.q J) hV (fun i => H*(chord ω i)⁻¹) ha
      (u:=W) (by
        intro i hi
        have hi' : i ≠ 0 := fun he => hi.1 (he.symm ▸ dvd_zero _)
        have hiZ : |(i:ℝ)| ≤ (J:ℝ) := by
          rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
          exact Nat.cast_le.mpr hi.2
        unfold W
        rw [sub_zero,mass,Set.indicator_of_mem hi,D,Coeff.diagonal_apply,norm_mul,norm_mode,
          inverse_norm _ _ _ hi',mass]
        have hn : 0 ≤ (chord ω i)⁻¹*‖f i‖ := mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (norm_nonneg _)
        calc
          _ ≤ weight ρ i*((2*Real.pi*J)*((chord ω i)⁻¹*‖f i‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hiZ (by positivity)) hn) (weight_pos _ _).le
          _ = _ := by unfold H; ring)
      (fun i hi => Set.indicator_of_notMem hi _)
  simpa only [sub_zero,V,H,C,mul_assoc] using hh

end KAM.III.History

namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Flow

theorem retained_derivative_price {ω p : ℝ} (u : CF.Pair ω) (hp : 1 ≤ p)
    (hU : p^(1/2:ℝ) ≤ 2*(u.q:ℝ)) :
    let J := ⌊p^(0.711:ℝ)⌋₊
    2*(2*Real.pi*J)*(2*(u.q:ℝ)*(2*Real.pi))*Real.sqrt (2*((J:ℝ)/u.q)+3) ≤
      (16*Real.pi^2*Real.sqrt 7)*(u.q:ℝ)*p := by
  intro J
  have hp' := zero_lt_one.trans_le hp
  have hJ : (J:ℝ) ≤ p^(0.711:ℝ) := Nat.floor_le (by positivity)
  have h₁ : (J:ℝ)/(u.q:ℝ) ≤ 2*p^(0.211:ℝ) := by
    apply (div_le_iff₀ u.qpos).2
    calc
      _ ≤ p^(0.711:ℝ) := hJ
      _ = p^(0.211:ℝ)*p^(1/2:ℝ) := by rw [← Real.rpow_add hp']; norm_num
      _ ≤ p^(0.211:ℝ)*(2*(u.q:ℝ)) :=
        mul_le_mul_of_nonneg_left hU (by positivity)
      _ = _ := by ring
  have h₂ : Real.sqrt (2*((J:ℝ)/u.q)+3) ≤ Real.sqrt 7*p^(0.1055:ℝ) := by
    have hh := Real.one_le_rpow hp (by norm_num : (0:ℝ)≤0.211)
    have ha : 2*((J:ℝ)/u.q)+3 ≤ 7*p^(0.211:ℝ) := by linarith only [h₁,hh]
    refine (Real.sqrt_le_sqrt ha).trans_eq ?_
    rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤7),Real.sqrt_eq_rpow (p^(0.211:ℝ)),← Real.rpow_mul hp'.le]
    congr 2
    norm_num
  have h₃ := mul_le_mul hJ h₂ (by positivity) (by positivity)
  have h₄ : (J:ℝ)*Real.sqrt (2*((J:ℝ)/u.q)+3) ≤ Real.sqrt 7*p := by
    refine h₃.trans ((le_of_eq ?_).trans (mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.8165:ℝ) ≤ 1)))
      (Real.sqrt_nonneg _)))
    rw [mul_left_comm,← Real.rpow_add hp']
    norm_num
  nlinarith only [mul_le_mul_of_nonneg_left h₄ (show 0 ≤ 16*Real.pi^2*(u.q:ℝ) by positivity)]

theorem off_sixth_with_tail {ω ρ R p A X G : ℝ} (hw : Irrational ω)
    (u : CF.Pair ω) (hp : 1 ≤ p) (hU : p^(1/2:ℝ) ≤ 2*(u.q:ℝ))
    (hJ : (⌊p^(0.711:ℝ)⌋₊:ℝ) ≤ (u.Q:ℝ)/2) (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2)
    (hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^G ≤ weight R i)
    {f v : Seq} (hf : Energy ρ f A) (hv : Mem (ρ+R) (D v)) (hX : size (ρ+R) (D v) ≤ X)
    (b : Bool) (he : inverseEquation b ω v=f) :
    Mem ρ (Lattice.drop u.q (D v)) ∧
    size ρ (Lattice.drop u.q (D v)) ≤
      (16*Real.pi^2*Real.sqrt 7)*(u.q:ℝ)*p*A+p^(-G)*X := by
  let J := ⌊p^(0.711:ℝ)⌋₊
  let S : Set ℤ := {i | J < i.natAbs}
  let l := (retainedOff u.q J).indicator (D (inverse b ω f))
  let h := (Lattice.off u.q).indicator (S.indicator (D v))
  have hc := retained_derivative_bound u hJ hQ b hf
  have hd := high_cut_tail hp hg hv
  have hh : l+h = Lattice.drop u.q (D v) := by
    funext i
    by_cases hi : (u.q:ℤ) ∣ i <;> by_cases hj : J < i.natAbs
    · have hn : i ∉ retainedOff u.q J := fun he => he.1 hi
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem hn]
    · have hn : i ∉ retainedOff u.q J := fun he => he.1 hi
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem hn]
    · have hn : i ∉ retainedOff u.q J := fun he => hj.not_ge he.2
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_notMem hn,S,hj]
    · have hi₀ : i ≠ 0 := fun h => hi (h.symm ▸ dvd_zero _)
      have hR : i ∈ retainedOff u.q J := ⟨hi,le_of_not_gt hj⟩
      simp [l,h,Lattice.drop,Lattice.off,hi,Set.indicator_of_mem hR,S,hj,
        D,Coeff.diagonal_apply,← he,solve_inverseEquation b ω hw v hi₀]
  have ht := restrict_set hd.1 (Lattice.off u.q)
  rw [← hh]
  exact ⟨(hc.1.add ht.1).1,(hc.1.add ht.1).2.trans
    (add_le_add (hc.2.trans (mul_le_mul_of_nonneg_right (retained_derivative_price u hp hU) hf.1))
      (ht.2.trans (hd.2.trans (mul_le_mul_of_nonneg_left hX (by positivity)))))⟩

end KAM.III.History

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Slow Filter Topology
open Wiener (X proj)

def quietSixthOffCost : ℝ := (16*Real.pi^2*Real.sqrt 7)*sFiveCost+65536*zFiveCost

theorem Realization.quiet_sixth_off {ω C : ℝ} {hw : Irrational ω} (h : Realization hw)
    (reg : Shell.Regime ω 2 1 C r) :
    ∀ᶠ j in atTop, (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let t := (blocks j).t
      let K := ⌊High.H p⌋₊
      ∀ {L : ℕ}, K ≤ L → (L:ℝ) ≤ High.M p → ∀ {f : X}, proj L f=f → ‖f‖ ≤ t →
      3*t ≤ Shell.small 2 C r → ∃ ξ, QuietLink ω t K L f ξ ∧
      let z := Lattice.drop (blocks j).U.curr (jet 6 (Flow.current ω (Relative.prefixLift ω f K) ξ))
      Mem 0 z ∧ size 0 z ≤ quietSixthOffCost*((blocks j).U.curr:ℝ)*p*(High.H p)^5*High.gamma p ‖f‖ := by
  have hG := blocks_P_tendsto.eventually (high_cut_guard (A:=4) (c:=1/65536) (by norm_num))
  have hJ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.289)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (max 2 (2*Real.pi)))
  have hU₂ := ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp blocks_P_tendsto).eventually
    (eventually_ge_atTop (2:ℝ))
  filter_upwards [h.quiet_field_jets reg,hG,hJ,hU₂] with j hA hG hJ hU₂
  intro hq
  dsimp only
  intro L hKL hl f hf hft hs
  let p := ((blocks j).P.curr:ℝ)
  let U := (blocks j).U.curr
  let Γ := High.gamma p ‖f‖
  let K := ⌊High.H p⌋₊
  let ρ := flowWidth L/2
  let A := sFiveCost*(High.H p)^5*Γ
  let B := zFiveCost*(High.H p)^5*Γ
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp' := zero_lt_one.trans_le hp
  have hU : 0 < U := (blocks j).U_valid.1.trans_le (blocks j).U_valid.2
  have hU₁ : 1 ≤ (U:ℝ) := Nat.one_le_cast.mpr hU
  have hΓ : 0 ≤ Γ := Flow.gamma_nn hp' (norm_nonneg f)
  have hK : 0 < K := (High.natural_split hp).1
  have hL : 0 < L := hK.trans_le hKL
  have hρ : 0 < ρ := half_pos (flowWidth_pos hL)
  have hW : flowWidth L = ρ+ρ := by unfold ρ; ring
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp' _
  obtain ⟨hC₀,hC₁⟩ := quiet_cost_positive
  have hAn : 0 ≤ A := by unfold A; positivity
  have hBn : 0 ≤ B := by unfold B; positivity
  have hg : ∀ i : ℤ, p^(0.711:ℝ) ≤ |(i:ℝ)| → p^(4:ℝ) ≤ weight ρ i := by
    apply hG
    rw [show ρ=(1/65536:ℝ)/(L:ℝ) from by unfold ρ flowWidth Relative.narrow; push_cast; ring]
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hl
  let u := CF.pair hw (uIndex j)
  have hu : u.q=U := (h.U j).symm
  have hPn : u.Q=(blocks j).P.curr := (h.P j).symm
  have hP : (u.Q:ℝ)=p := by rw [hPn]
  have hU' : p^(1/2:ℝ) ≤ 2*(u.q:ℝ) := by rw [hu]; exact (blocks j).half_scale
  have hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2 := by
    have hu'' : (U:ℝ) ≤ p^(1/2:ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact (Real.le_sqrt (by positivity) hp'.le).mpr (blocks j).P_ge_square
    have hx := mul_le_mul_of_nonneg_right (show 2 ≤ p^(1/2:ℝ) from hU₂) (Real.rpow_nonneg hp'.le (1/2:ℝ))
    rw [← Real.rpow_add hp',show ((1/2:ℝ)+(1/2))=1 by norm_num,Real.rpow_one] at hx
    rw [hu,hP]
    linarith only [hx,hu'']
  have hJ' : (⌊p^(0.711:ℝ)⌋₊:ℝ) ≤ (u.Q:ℝ)/2 := by
    have hx := mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (show max 2 (2*Real.pi) ≤ p^(0.289:ℝ) from hJ)) (Real.rpow_nonneg hp'.le (0.711:ℝ))
    rw [← Real.rpow_add hp',show ((0.289:ℝ)+0.711)=1 by norm_num,Real.rpow_one] at hx
    rw [hP]
    exact (Nat.floor_le (by positivity)).trans (by linarith only [hx])
  obtain ⟨ξ,hξ,_,hZ,hS⟩ := hA hq hKL hl hf hft hs
  refine ⟨ξ,hξ,?_⟩
  let z := Flow.current ω (Relative.prefixLift ω f K) ξ
  let s := Flow.source ω (Relative.prefixLift ω f K) ξ
  let v := jet 5 z
  let f₅ := jet 5 s
  have hv₅ : Mem (flowWidth L) v := (hZ 5 (by norm_num)).1
  have hv₅' : size (flowWidth L) v ≤ p*B := ((hZ 5 (by norm_num)).2).trans_eq (by unfold B zFiveCost; ring)
  have hs₅ : Mem (flowWidth L) f₅ := (hS 5 (by norm_num)).1
  have hs₅' : ∀ w ∈ tube (flowWidth L), ‖eval f₅ w‖ ≤ A := (hS 5 (by norm_num)).2
  have hs₀ : f₅ 0=0 := by unfold f₅; rw [jet_apply]; simp [mode]
  have he : inverseEquation true ω v=f₅ := by rw [jet_inverseEquation]; rfl
  have hfE : Energy ρ f₅ A := energy_open hρ
    (fun _ _ ha => (hs₅.restrict (ha.le.trans (by linarith only [hW,hρ]))).1)
    (fun z hz => hs₅' z (hz.le.trans (by linarith only [hW,hρ])))
  have hE : Energy 0 f₅ A := ⟨hfE.1,fun S =>
    (Finset.sum_le_sum (fun _ _ => pow_le_pow_left₀ (mass_nonneg _ _ _)
      (mul_le_mul_of_nonneg_right (weight_mono hρ.le _) (norm_nonneg _)) 2)).trans (hfE.2 S)⟩
  have hv_d := hv₅.derivative hρ
  rw [hW,add_sub_cancel_right,← hW] at hv_d
  have hρ' : ρ⁻¹=65536*(L:ℝ) := by unfold ρ flowWidth Relative.narrow; push_cast; field_simp; norm_num
  have hLp : (L:ℝ) ≤ p := hl.trans (by
    unfold High.M
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.71:ℝ) ≤ 1))
  have hT : size ρ (D v) ≤ p*p*(65536*B) := by
    refine (hv_d.2.trans (mul_le_mul_of_nonneg_left hv₅' (inv_nonneg.mpr hρ.le))).trans ?_
    rw [hρ']
    have hh := mul_le_mul_of_nonneg_right hLp (by positivity : 0 ≤ p*(65536*B))
    linarith only [hh]
  have hDv : Mem (0+ρ) (D v) := by rw [zero_add]; exact hv_d.1
  have hTv : size (0+ρ) (D v) ≤ p*p*(65536*B) := by rwa [zero_add]
  have h₆ := off_sixth_with_tail hw u hp hU' hJ' hQ hg hE hDv hTv true he
  rw [hu] at h₆
  have hfT : p^(-(4:ℝ))*(p*p*(65536*B)) ≤ (U:ℝ)*p*(65536*B) := by
    have h' := quiet_tail_unit hp (show 0 ≤ p*(65536*B) by positivity)
    have hh := le_mul_of_one_le_left (show 0 ≤ p*(65536*B) by positivity) hU₁
    linarith only [h',hh]
  refine ⟨h₆.1,h₆.2.trans ((add_le_add le_rfl hfT).trans_eq ?_)⟩
  unfold A B quietSixthOffCost
  ring

end KAM.III.History