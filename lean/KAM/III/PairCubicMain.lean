import KAM.III.PairHistorySingleton

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II Filter
open Wiener (X proj)

def rhoUpper : ℝ := (2:ℝ)^r*max (4*(1/2:ℝ)^(-r-2)) (4*(1/2:ℝ)^(2-r))
def loudGainLower : ℝ := (6:ℝ)^(-r-2)/4

theorem rhoUpper_pos : 0 < rhoUpper := by
  unfold rhoUpper
  exact mul_pos (by positivity) ((by positivity : (0:ℝ)<4*(1/2:ℝ)^(-r-2)).trans_le (le_max_left _ _))

theorem loudGainLower_pos : 0 < loudGainLower := by unfold loudGainLower; positivity

theorem Block.gain_lower (b : Block) {L : ℝ} (hL : 0 < L) (hL' : L ≤ 3*b.k) :
    loudGainLower*(b.P.curr:ℝ)^((1.72:ℝ)*(2-r)) ≤ gain r b.P.curr b.Q.curr L := by
  let p := (b.P.curr:ℝ)
  let q := (b.Q.curr:ℝ)
  have hp : 0 < p := Nat.cast_pos.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hq : 0 < q := Nat.cast_pos.mpr (b.Q_valid.1.trans_le b.Q_valid.2)
  have hK := kStar_pos hp
  have h₁ := hL'.trans (mul_le_mul_of_nonneg_left b.k_bounds.2 (by norm_num : (0:ℝ)≤3))
  change L ≤ 3*(2*kStar p) at h₁
  rw [← mul_assoc,show (3:ℝ)*2=6 by norm_num] at h₁
  have h₂ := Real.rpow_le_rpow_of_nonpos hL h₁ (by norm_num [r] : -r-2≤0)
  have h₃ := pow_le_pow_left₀ (show 0 ≤ p*(p^(1.72:ℝ)/2) by positivity)
    (mul_le_mul_of_nonneg_left b.Q_bounds.1 hp.le) 2
  change loudGainLower*p^((1.72:ℝ)*(2-r)) ≤ gain r p q L
  unfold gain
  change (p*(p^(1.72:ℝ)/2))^2 ≤ (p*q)^2 at h₃
  refine (le_of_eq ?_).trans (mul_le_mul h₃ h₂ (by positivity) (by positivity))
  symm
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤6) (kStar_pos hp).le]
  unfold loudGainLower kStar
  rw [← Real.rpow_mul hp.le,
    show (p*(p^(1.72:ℝ)/2))^2 = (1/4:ℝ)*p^(2+2*(1.72:ℝ)) by
      rw [Real.rpow_add hp,Real.rpow_two,show (2:ℝ)*1.72=1.72*2 by ring,Real.rpow_mul hp.le,Real.rpow_two]; ring,
    show (1/4:ℝ)*p^(2+2*(1.72:ℝ))*(6^(-r-2)*p^(alpha*(-r-2))) =
      (6^(-r-2)/4)*(p^(2+2*(1.72:ℝ))*p^(alpha*(-r-2))) by ring,
    ← Real.rpow_add hp]
  congr 2
  convert active_linear_exponent using 1; ring

theorem history_recovery_of_certificates {ω : ℝ} (hw : Irrational ω)
    (hstart : CF.den hw 1=1)
    (hR : ∀ i, CF.den hw (i+2)=historyDigit (i+1)*CF.den hw (i+1)+CF.den hw i)
    (hB : ∀ j, (blocks j).before =
      ⟨CF.den hw ((words j).length-1),CF.den hw (words j).length⟩) :
    ∃ t₀ U D : ℝ, 0 < t₀ ∧ 0 < U ∧ 0 < D ∧
      ∀ᶠ j in atTop, ∀ N : ℕ, N+1=(blocks j).k →
        let b := blocks j
        let w := window hw N
        let η := b.t
        let ρ := rho ω r N
        let H := (b.P.curr:ℝ)^delta
        let aCost := boundCost 2 1 r 0 U D
        let pCost := projectionCost 1 r 0 D
        let xCost := Transfer.comparison 2 1 r 0
        (η*ρ ≤ aCost*actualJ ω r 0 N (Sparse 1) η ∧
          actualJ ω r 0 N (Sparse 1) η ≤ actualB ω r 0 N (Sparse 1) η ∧
          actualB ω r 0 N (Sparse 1) η ≤
          (aCost*max 1 (gainCost r*Real.sqrt 16))*(η*ρ)) ∧
        actualJ ω r 0 N (fun _ => True) η ≤ actualB ω r 0 N (fun _ => True) η ∧
        actualB ω r 0 N (fun _ => True) η ≤
          (allCost 2 1 r 0*max 1 (gainCost r*Real.sqrt 8))*(η*ρ*H) ∧
        (∀ R : ℝ, w.projection r 0 (fun _ => True) η ≤ R*ρ →
          η*ρ ≤ 2*actualJ ω r 0 N (fun _ => True) η ∧
          actualJ ω r 0 N (fun _ => True) η ≤ actualB ω r 0 N (fun _ => True) η ∧
          actualB ω r 0 N (fun _ => True) η ≤ (2*xCost*(R+baseCost 1 r*max 1 (gainCost r*Real.sqrt 16)))*(η*ρ)) ∧
        (∀ m : ℝ, 0 < m → ∀ f : X, ∀ L : ℕ,
          proj N f=f → ‖f‖ ≤ η/2 → N<L → L≤w.Q → (L:ℝ)≤3*b.k →
          m*H ≤ projectedMass w.P L (Strip.carrier (L:ℤ) (axis ω r 0 f)) →
          (loudGainLower/rhoUpper/2*m)*(η*ρ*H) ≤
            (xCost*(2+pCost))*actualJ ω r 0 N (fun _ => True) η) := by
  let h : Assumptions ω 2 1 r 0 := ⟨hw,by norm_num,by norm_num,history_dioph hw hstart hR hB,
    by norm_num [r],le_rfl,by norm_num [r]⟩
  obtain ⟨t₀,_,U,D,ht₀,hU,hD,ha⟩ := arithmetic_common (by norm_num : (1:ℝ)≤2)
    (by norm_num : (0:ℝ)<1) (by norm_num [r] : (2:ℝ)*2+1≤r) (le_refl (0:ℝ))
  refine ⟨t₀,U,D,ht₀,hU,hD,?_⟩
  have hs := blocks_t_zero.eventually (gt_mem_nhds ht₀)
  filter_upwards [cubic_bracket_eventually,hs] with j hj ht
  intro N hN
  dsimp only
  let b := blocks j
  let w := window hw N
  have hp : 1 ≤ (b.P.curr:ℝ) := Nat.one_le_cast.mpr (b.P_valid.1.trans_le b.P_valid.2)
  have hx : 0 < b.t := by unfold Block.t; positivity
  have hPk : b.P.curr ≤ N+1 := by rw [hN]; exact hj.1
  have hkQ : 8*(N+1)<b.Q.curr := by rw [hN]; exact hj.2
  have hNQ : N+1 ≤ b.Q.curr := by omega
  have a := ha h hx ht.le
  have hNK : (N:ℝ)+1 ≤ 2*(b.P.curr:ℝ)^alpha := by
    have he : (N:ℝ)+1 = (b.k:ℝ) := by exact_mod_cast hN
    rw [he]; exact b.k_bounds.2
  have he := history_window hw hR hB j hPk hkQ
  obtain ⟨hP,hQ⟩ := block_PQ hw hR hB j
  have hwP : w.P=b.P.curr := (congrArg CF.Pair.q he).trans hP.symm
  have hwQ : w.Q=b.Q.curr := (congrArg CF.Pair.Q he).trans hQ.symm
  have hUU := congrArg DenState.curr (block_U hw hR hB j)
  have hN₀ : 0 < uIndex j := by unfold uIndex; have := words_length j; omega
  have hCurv := history_curvature h w b hN₀ hUU hP hQ he
  have hS := singleton_cap hw hstart hR hB j hPk hkQ
  have h₁ := sparse_bill hp (by norm_num : (0:ℝ)≤2) (by norm_num : (0:ℝ)≤8)
    (first_pos N).le (GcdReduce.single_nonneg ω r w.P N) hNK hS
  have h₂ := curvature_bill hp (by norm_num : (0:ℝ)≤2) (w.curvature_pos hw r).le hNK hCurv
  rw [← hwP] at h₁
  have hBill : b.t*((N:ℝ)+1)*w.curvature r ≤ 8*(w.P:ℝ)^2*((b.P.curr:ℝ)^delta)^2 := by
    simpa only [Block.t,hwP,show (2:ℝ)*4=8 by norm_num] using h₂
  have hRho : rho ω r N ≤ rhoUpper*((b.P.curr:ℝ)^((1.72:ℝ)*(2-r))) :=
    (history_rho hw hstart hR hB j N hN hNQ).2
  have hBillS : ((N:ℝ)+1)*singleMaximum ω r w.P N ≤ 16*(w.P:ℝ)^2 :=
    by simpa only [show (2:ℝ)*8=16 by norm_num] using h₁
  have hBase := w.base_sparse a.data a.pos a.one
  have hCost := w.cost_limit a.data a.one (by norm_num : (0:ℝ)<16)
    (GcdReduce.single_nonneg ω r w.P N) hBillS
  simp only [sub_zero] at hBase hCost
  have hBρ : w.envelope r b.t (w.baseWeight r) ≤
      (baseCost 1 r*max 1 (gainCost r*Real.sqrt 16))*rho ω r N :=
    (hBase.trans (mul_le_mul_of_nonneg_left hCost (zero_le_one.trans (baseCost_ge 1 r)))).trans_eq
      (by ring)
  refine ⟨sparse_upto a w (by norm_num) hBillS,(a.costs w (ok := fun _ => True) trivial).2.1,
    curvature_upto a w (by norm_num) (Real.one_le_rpow hp delta_exact.2.le) hBill,
    fun _ hproj => quiet_upto a w hproj hBρ,?_⟩
  intro m hm f L hf ht' hL hLQ hL' hMass
  have hgl := b.gain_lower (Nat.cast_pos.mpr (Nat.zero_lt_of_lt hL)) hL'
  have hRho' : (loudGainLower/rhoUpper)*rho ω r N ≤
      loudGainLower*((b.P.curr:ℝ)^((1.72:ℝ)*(2-r))) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ rhoUpper_pos]
    exact (mul_le_mul_of_nonneg_left hRho loudGainLower_pos.le).trans_eq (by ring)
  have hgl' : (loudGainLower/rhoUpper)*rho ω r N ≤ gain r w.P w.Q L := by
    rw [hwP,hwQ]
    exact hRho'.trans hgl
  have hh := witness_lower a w (div_pos loudGainLower_pos rhoUpper_pos)
    (mul_pos hm (by positivity)) hf ht' hL hLQ hgl' hMass
  exact (le_of_eq (by ring)).trans hh

end KAM.III.History
