import KAM.III.ProfilePulledForce
import KAM.II.PureRows
import KAM.I.JetLowerTest

/-! Quantitative Wiener and tail bounds for the scaled smooth pullback force. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset Set
open Wiener (X proj)
open scoped ContDiff

theorem smooth_coeff_jet_bound {F : ℝ → ℂ} (hF : ContDiff ℝ ∞ F)
    (hper : Function.Periodic F 1) (n : ℕ) {M : ℝ}
    (hM : ∀ x, ‖iteratedDeriv n F x‖ ≤ M) (k : ℤ) :
    |(k:ℝ)| ^n*‖Smooth.coeff F k‖ ≤ M := by
  induction n generalizing F with
  | zero =>
    rw [pow_zero,one_mul]
    have hb (x : ℝ) (_hx : x ∈ Set.uIoc (0:ℝ) 1) : ‖wave (-k) x * F x‖ ≤ M := by
      rw [norm_mul,wave_real,one_mul]
      simpa only [iteratedDeriv_zero] using hM x
    simpa [Smooth.coeff] using intervalIntegral.norm_integral_le_of_norm_le_const hb
  | succ n ih =>
    have hJ (x : ℝ) : ‖iteratedDeriv n (deriv F) x‖ ≤ M := by
      rw [← iteratedDeriv_succ']
      exact hM x
    have H := ih (contDiff_infty_iff_deriv.mp hF).2 (Smooth.periodic_deriv hper) hJ
    rw [Smooth.coeff_deriv hF hper,norm_mul,norm_mode] at H
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left (abs_nonneg _) (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi]))
      (norm_nonneg _)) (by positivity)).trans H

theorem real_smooth_coeff_jet_bound {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : Function.Periodic F 1) (n : ℕ) {M : ℝ}
    (hM : ∀ x, |iteratedDeriv n F x| ≤ M) (k : ℤ) :
    |(k:ℝ)| ^n*‖unitCoeff (fun x => (F x:ℂ)) k‖ ≤ M := by
  have hg : ContDiff ℝ ∞ (fun x => (F x:ℂ)) := Complex.ofRealCLM.contDiff.comp hF
  have hgp : Function.Periodic (fun x => (F x:ℂ)) 1 := fun x => congrArg Complex.ofReal (hper x)
  have hMb (x : ℝ) : ‖iteratedDeriv n (fun x => (F x:ℂ)) x‖ ≤ M := by
    rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    change ‖iteratedFDeriv ℝ n (Complex.ofRealLI ∘ F) x‖ ≤ M
    rw [Complex.ofRealLI.norm_iteratedFDeriv_comp_left (hF.of_le (WithTop.coe_le_coe.mpr (le_top : (n:ℕ∞) ≤ ⊤))).contDiffAt,
      norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
    · exact hM x
    · exact_mod_cast (le_rfl : (n:ℕ∞) ≤ n)
  simpa only [Smooth.coeff,unitCoeff,mul_comm (wave (-k) _)] using smooth_coeff_jet_bound hg hgp n hMb k

theorem sum_dilated_majorant {D : ℕ} (hD : 0 < D) {f g : ℤ → ℝ}
    (hf : ∀ k, 0 ≤ f k) (hf₀ : ∀ k, ¬(D:ℤ) ∣ k → f k=0) (hg : Summable g)
    (hgn : ∀ k, 0 ≤ g k) (hbound : ∀ k, f ((D:ℤ)*k) ≤ g k) :
    Summable f ∧ (∑' k, f k) ≤ ∑' k, g k := by
  classical
  have hD₀ : (D:ℤ) ≠ 0 := by exact_mod_cast hD.ne'
  have hsum (S : Finset ℤ) : ∑ k ∈ S, f k ≤ ∑' k, g k := by
    let S₀ := S.filter (fun k => (D:ℤ) ∣ k)
    let e (k : ℤ) := k/(D:ℤ)
    have hinj : Set.InjOn e (↑S₀ : Set ℤ) := by
      intro a ha b hb he
      have ha' := (mem_filter.mp ha).2
      have hb' := (mem_filter.mp hb).2
      dsimp [e] at he
      have ha0 := Int.ediv_mul_cancel ha'
      have hb0 := Int.ediv_mul_cancel hb'
      rw [he,hb0] at ha0
      exact ha0.symm
    have hh : ∑ k ∈ S, f k = ∑ k ∈ S₀, f k := by
      rw [sum_filter]
      apply sum_congr rfl
      intro k _
      by_cases hk : (D:ℤ) ∣ k
      · rw [if_pos hk]
      · rw [if_neg hk,hf₀ k hk]
    rw [hh]
    calc
      _ ≤ ∑ k ∈ S₀, g (e k) := by
        apply sum_le_sum
        intro k hk
        have h := (mem_filter.mp hk).2
        have hE := Int.ediv_mul_cancel h
        have H := hbound (e k)
        unfold e at H
        rwa [mul_comm (D:ℤ),hE] at H
      _ = ∑ k ∈ S₀.image e, g k := (sum_image hinj).symm
      _ ≤ _ := hg.sum_le_tsum _ (fun k _ => hgn k)
  exact ⟨summable_of_sum_le hf hsum,(summable_of_sum_le hf hsum).tsum_le_of_sum_le hsum⟩

def forceSeriesMass : ℝ := ∑' k : ℤ, 1/|(k:ℝ)| ^2

theorem forceSeriesMass_nonneg : 0 ≤ forceSeriesMass := tsum_nonneg fun _ => by positivity

theorem forceSeriesMass_summable : Summable (fun k : ℤ => 1/|(k:ℝ)| ^2) := by
  simp only [sq_abs]
  exact Real.summable_one_div_int_pow.mpr (by decide)

theorem build_weighted_smooth_real_force {F : ℝ → ℝ} (hF : ContDiff ℝ ∞ F)
    (hper : Function.Periodic F 1) (hMean : (∫ y in (0:ℝ)..1, F y)=0)
    {D : ℕ} (hD : 0 < D) {M₈ M₂₄ : ℝ} (h₈ : 0 ≤ M₈) (h₂₄ : 0 ≤ M₂₄)
    (hF₈ : ∀ y, |iteratedDeriv 8 F y| ≤ M₈)
    (hF₂₄ : ∀ y, |iteratedDeriv 24 F y| ≤ M₂₄) :
    ∃ X₀ : X, (∀ x, Shell.realForce (Jet.unpack r X₀) x=F ((D:ℝ)*x)) ∧
      ‖X₀‖ ≤ forceSeriesMass*(D:ℝ)^r*M₈ ∧
      ∀ H : ℕ, 0 < H →
        ‖X₀-proj H X₀‖ ≤ forceSeriesMass*(D:ℝ)^r*M₂₄*((D:ℝ)/(H:ℝ))^16 := by
  let G (x : ℝ) : ℂ := F ((D:ℝ)*x)
  let c := unitCoeff G
  let c₀ := unitCoeff (fun x => (F x:ℂ))
  let m (k : ℤ) := Wiener.weight r k*‖c k‖
  have hF' : Continuous (fun x => (F x:ℂ)) := Complex.continuous_ofReal.comp hF.continuous
  have hP' : Function.Periodic (fun x => (F x:ℂ)) 1 := fun x => congrArg Complex.ofReal (hper x)
  have hC (k : ℤ) : c k = if (D:ℤ) ∣ k then c₀ (k/(D:ℤ)) else 0 :=
    Pure.compressed_row D hD _ hF' hP' k
  have hc (k : ℤ) : c ((D:ℤ)*k)=c₀ k := by
    rw [hC,if_pos (dvd_mul_right _ _),Int.mul_ediv_cancel_left _ (by exact_mod_cast hD.ne')]
  have hz : c 0=0 := by rw [← mul_zero (D:ℤ),hc]; simp [c₀,unitCoeff,intervalIntegral.integral_ofReal,hMean]
  have hD₁ : 1 ≤ (D:ℝ) := Nat.one_le_cast.mpr hD
  have hDp : 0 < (D:ℝ) := Nat.cast_pos.mpr hD
  have hpow (k : ℤ) (hk : k ≠ 0) :
      Wiener.weight r ((D:ℤ)*k) = (D:ℝ)^r*|(k:ℝ)| ^r := by
    have hk₁ : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk
    unfold Wiener.weight
    rw [Int.cast_mul,Int.cast_natCast,abs_mul,abs_of_pos hDp,
      max_eq_right (one_le_mul_of_one_le_of_one_le hD₁ hk₁),Real.mul_rpow hDp.le (abs_nonneg _)]
  have hm₀ (k : ℤ) : 0 ≤ m k := mul_nonneg (Wiener.weight_pos r k).le (norm_nonneg _)
  have hm (k : ℤ) : m ((D:ℤ)*k) ≤ ((D:ℝ)^r*M₈)*(1/|(k:ℝ)| ^2) := by
    by_cases hk₀ : k=0
    · simp [hk₀,m,hz]
    have hk₁ : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
    have hk : 0 < |(k:ℝ)| := zero_lt_one.trans_le hk₁
    have hEight := real_smooth_coeff_jet_bound hF hper 8 hF₈ k
    change |(k:ℝ)| ^8*‖c₀ k‖ ≤ M₈ at hEight
    have hSix := (mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num [r] : r ≤ 6)).trans
        (by rw [Real.rpow_ofNat])) (norm_nonneg (c₀ k)))
    have hNorm : |(k:ℝ)| ^r*‖c₀ k‖ ≤ M₈*(1/|(k:ℝ)| ^2) := hSix.trans (by
      rw [mul_one_div,le_div_iff₀ (sq_pos_of_pos hk)]
      nlinarith only [hEight])
    unfold m
    rw [hpow k hk₀,hc,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hNorm (by positivity)).trans_eq (by ring)
  have hms := sum_dilated_majorant hD hm₀ (fun k hk => by simp [m,hC k,if_neg hk])
    (forceSeriesMass_summable.mul_left ((D:ℝ)^r*M₈))
    (fun k => by positivity) hm
  have hMem : Wiener.Mem (Wiener.weight r) c := hms.1
  have hCont : Continuous G := hF'.comp (continuous_const.mul continuous_id)
  have hPer : Function.Periodic G 1 := by
    intro x
    unfold G
    rw [mul_add,mul_one]
    simpa using hP'.nat_mul D ((D:ℝ)*x)
  have hc0 : Strip.Mem 0 c := by
    unfold Strip.Mem Strip.mass
    simp only [Strip.weight,zero_mul,mul_zero,Real.exp_zero,one_mul]
    exact hMem.of_nonneg_of_le (fun k => norm_nonneg (c k))
      (fun k => le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one (by norm_num [r]) k))
  have he : ∀ x : ℝ, eval c x=G x := by
    have hcEq : c = Smooth.coeff G := by funext k; simp [c,Smooth.coeff,unitCoeff,mul_comm]
    intro x
    rw [hcEq]
    exact Smooth.rebuild hCont hPer (hcEq ▸ hc0) x
  have hcReal : RealSeq c := by
    apply hc0.real_of_eval le_rfl
    intro x
    rw [he]
    rfl
  let z := Wiener.pack (Wiener.weight_pos r) hMem
  have hZX : z ∈ X := by
    change z 0=0 ∧ ∀ k, z (-k)=star (z k)
    refine ⟨by change ((Wiener.weight r 0:ℝ):ℂ)*c 0=0; rw [hz,mul_zero],?_⟩
    intro k
    change ((Wiener.weight r (-k):ℝ):ℂ)*c (-k)=star (((Wiener.weight r k:ℝ):ℂ)*c k)
    simp [Wiener.weight_neg,hcReal k]
  let X₀ : X := ⟨z,hZX⟩
  have hZ : Jet.unpack r X₀=c := Wiener.coeff_pack (Wiener.weight_pos r) hMem
  refine ⟨X₀,fun x => by rw [Shell.realForce,hZ,he]; rfl,?_,?_⟩
  · rw [Jet.unpack_norm r,hZ]
    exact hms.2.trans_eq (by rw [tsum_mul_left]; unfold forceSeriesMass; ring)
  · intro H hH
    -- The same lattice estimate applied to the complementary Fourier modes.
    let tail (k : ℤ) := if H < k.natAbs then m k else 0
    have hTail₀ (k : ℤ) : 0 ≤ tail k := by unfold tail; split; exact hm₀ k; exact le_rfl
    have hTailZ (k : ℤ) (hk : ¬(D:ℤ) ∣ k) : tail k=0 := by
      unfold tail m
      simp [hC k,if_neg hk]
    let D₀ := (D:ℝ)^r*M₂₄*((D:ℝ)/(H:ℝ))^16
    have hTail (k : ℤ) : tail ((D:ℤ)*k) ≤ D₀*(1/|(k:ℝ)| ^2) := by
      unfold tail
      split
      next hk =>
        have hk₀ : k ≠ 0 := by intro he; simp [he] at hk
        have hk₁ : 1 ≤ |(k:ℝ)| := by exact_mod_cast Int.one_le_abs hk₀
        have hkP := zero_lt_one.trans_le hk₁
        have hHK : (H:ℝ) ≤ (D:ℝ)*|(k:ℝ)| := by
          have H' : (H:ℝ) ≤ (((D:ℤ)*k).natAbs:ℝ) := Nat.cast_le.mpr hk.le
          have hK : (k.natAbs:ℝ)=|(k:ℝ)| := by rw [← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
          rwa [Int.natAbs_mul,Int.natAbs_natCast,Nat.cast_mul,hK] at H'
        have hH₀ : 0 < (H:ℝ) := Nat.cast_pos.mpr hH
        have hRatio : |(k:ℝ)|⁻¹ ≤ (D:ℝ)/(H:ℝ) := by
          rw [inv_eq_one_div,div_le_div_iff₀ hkP hH₀,one_mul]
          exact hHK
        have hBig := real_smooth_coeff_jet_bound hF hper 24 hF₂₄ k
        change |(k:ℝ)| ^24*‖c₀ k‖ ≤ M₂₄ at hBig
        have hSix : |(k:ℝ)| ^r ≤ |(k:ℝ)| ^6 := by
          rw [← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le hk₁ (by norm_num [r])
        have hB : |(k:ℝ)| ^r*‖c₀ k‖ ≤ M₂₄*(|(k:ℝ)|⁻¹)^16*(1/|(k:ℝ)| ^2) := by
          refine (mul_le_mul_of_nonneg_right hSix (norm_nonneg _)).trans ?_
          have hD := mul_le_mul_of_nonneg_left hBig (show 0 ≤ (|(k:ℝ)|⁻¹)^18 by positivity)
          have hE : (|(k:ℝ)|⁻¹)^18*(|(k:ℝ)| ^24*‖c₀ k‖) =
              |(k:ℝ)| ^6*‖c₀ k‖ := by
            field_simp [hkP.ne']
          rw [hE] at hD
          exact hD.trans_eq (by ring)
        have hPow := pow_le_pow_left₀ (inv_nonneg.mpr hkP.le) hRatio 16
        unfold m D₀
        rw [hpow k hk₀,hc,mul_assoc]
        have Hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hPow h₂₄)
          (show 0 ≤ 1/|(k:ℝ)| ^2 by positivity)
        exact (mul_le_mul_of_nonneg_left (hB.trans Hb) (by positivity)).trans_eq (by ring)
      next _ => positivity
    have ht := sum_dilated_majorant hD hTail₀ hTailZ (forceSeriesMass_summable.mul_left D₀)
      (fun k => by unfold D₀; positivity) hTail
    rw [Jet.unpack_norm r,map_sub]
    have hrow (k : ℤ) : (Jet.unpack r X₀-Jet.unpack r (proj H X₀)) k =
        if H<k.natAbs then c k else 0 := by
      have heP : Jet.unpack r (proj H X₀) k = if k.natAbs ≤ H then Jet.unpack r X₀ k else 0 :=
        Wiener.coeff_proj _ _ _ _
      rw [Pi.sub_apply,heP,hZ]
      by_cases hk : H < k.natAbs
      · rw [if_pos hk,if_neg (not_le_of_gt hk),sub_zero]
      · rw [if_neg hk,if_pos (le_of_not_gt hk),sub_self]
    unfold Wiener.size
    simp_rw [hrow]
    have hEq : (fun k : ℤ => Wiener.weight r k*‖if H<k.natAbs then c k else 0‖)=tail := by
      funext k
      unfold tail m
      split <;> simp
    rw [hEq]
    exact ht.2.trans_eq (by rw [tsum_mul_left]; unfold D₀ forceSeriesMass; ring)

end KAM.III.Profile
