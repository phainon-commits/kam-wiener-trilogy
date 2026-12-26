import KAM.III.PairFarScore
import KAM.II.TransferProjection
import KAM.II.EnvelopeOutside

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.I.Strip KAM.II Filter
open Wiener (X proj)

theorem projected_residue {P L : ℕ} {f : Seq} {M : ℝ} (hf : Mem 0 f)
    (hm : ResidueBound P f M) : projectedMass P L f ≤ M := by
  let a : ℤ → ℝ := fun i => if |(i:ℝ)-L|≤(L:ℝ)/10 ∧ (P:ℤ)∣i then ‖f i‖ else 0
  let b : ℤ → ℝ := fun i => if i%(P:ℤ)=0%(P:ℤ) then ‖f i‖ else 0
  have hs := hf.abs_summable le_rfl
  have ha : Summable a := hs.of_nonneg_of_le
    (fun i => by unfold a; split <;> positivity)
    (fun i => by unfold a; split <;> simp)
  have hb : Summable b := hs.of_nonneg_of_le
    (fun i => by unfold b; split <;> positivity)
    (fun i => by unfold b; split <;> simp)
  apply (ha.tsum_le_tsum _ hb).trans (hm 0)
  intro i
  unfold a b
  split
  · rename_i hi
    rw [Int.dvd_iff_emod_eq_zero.mp hi.2, Int.zero_emod, if_pos rfl]
  · split <;> positivity

variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
include h

theorem projection_P {C t₀ C₀ : ℝ} {J : ℕ}
    (hC₀ : 0 < C₀) (hreg : Shell.Regime ω 2 1 C r)
    (hcentral : ∀ j ≥ J, ∀ L : ℕ, h.P j ≤ L → (L:ℝ) ≤ lStar (h.P j) →
      ∀ G : X, proj L G = G → ‖G‖ ≤ t₀ →
      projectedMass (h.P j) L (carrier (L:ℤ) (axis ω r 0 G)) ≤
      1+C₀*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀))
    {N j : ℕ} (w : Window ω N) (he : w.u = CF.pair hw (h.index j+1))
    (_hk : (h.P j:ℝ) ≤ (N:ℝ)+1)
    {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) (ht₀ : t ≤ t₀) (htS : t ≤ Shell.small 2 C r) :
    w.projection r 0 (fun _ => True) t ≤
      (4*2^r*(1+Window.outsideCost r)+ (2*(h.Q J:ℝ)+1) +
        (1+C₀*(2+(2:ℝ)^r)) +
        Transfer.largestFactor 2 1 r 0*(1+2*(2:ℝ)^r)) * h.secondProfile j ((N:ℝ)+1) := by
  let Z := h.secondProfile j ((N:ℝ)+1)
  let A := 4*2^r*(1+Window.outsideCost r)+ (2*(h.Q J:ℝ)+1) +
        (1+C₀*(2+(2:ℝ)^r)) +
        Transfer.largestFactor 2 1 r 0*(1+2*(2:ℝ)^r)
  have hρ : rho ω r N ≤ 4*(2:ℝ)^r*Z := by
    have hh := KAM.II.Fixed.block_upper hw h.data (h.index j+1) N
    simp only [sub_zero] at hh
    rw [show 4*(2:ℝ)^r*Z=(2:ℝ)^r*(4*Z) by ring]
    refine hh.trans (mul_le_mul_of_nonneg_left ?_ (by positivity : (0:ℝ) ≤ 2^r))
    have hg : gain r (h.P j) (h.Q j) ((N:ℝ)+1) ≤ Z := le_max_right _ _
    have hZ : 0 ≤ Z := by exact (by unfold gain; positivity : 0 ≤ gain r (h.P j) (h.Q j) ((N:ℝ)+1)).trans hg
    exact max_le (hg.trans (le_mul_of_one_le_left hZ (by norm_num)))
      ((h.star_P j).2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)))
  -- A common positive constant may be enlarged without changing the score.
  have hp : w.P = h.P j := congrArg CF.Pair.q he
  have hq : w.Q = h.Q j := congrArg CF.Pair.Q he
  have hZ : 0 ≤ Z := by unfold Z secondProfile; positivity
  have hO := Window.outsideCost_pos r
  have hF := Transfer.largestFactor_pos 2 1 r 0
  have hNon : ∀ x : ℝ, x ≤ A → 0 ≤ Z → x*Z ≤ A*Z :=
    fun _ hx hz => mul_le_mul_of_nonneg_right hx hz
  have hA : 0 ≤ 4*(2:ℝ)^r*(1+Window.outsideCost r) := by positivity
  have hB : 0 ≤ 2*(h.Q J:ℝ)+1 := by positivity
  have hC : 0 ≤ 1+C₀*(2+(2:ℝ)^r) := by positivity
  have hD : 0 ≤ Transfer.largestFactor 2 1 r 0*(1+2*(2:ℝ)^r) := by positivity
  have hEarly : (2*(h.Q J:ℝ)+1) ≤ A := by unfold A; linarith
  have hNear : (1+C₀*(2+(2:ℝ)^r)) ≤ A := by unfold A; linarith
  have hFar : Transfer.largestFactor 2 1 r 0*(1+2*(2:ℝ)^r) ≤ A := by unfold A; linarith
  have hOut : Window.outsideCost r*(4*(2:ℝ)^r) ≤ A := by
    unfold A
    nlinarith [show 0 ≤ 4*(2:ℝ)^r by positivity]
  have hA₀ : 4*(2:ℝ)^r ≤ A := by
    unfold A
    nlinarith [mul_nonneg hO.le (show 0 ≤ 4*(2:ℝ)^r by positivity)]
  apply w.projection_le (by simpa only [sub_zero] using hρ.trans (hNon _ hA₀ hZ))
  intro g L hg hL hLQ
  have hL₀ : 0 < L := Nat.zero_lt_of_lt hL
  have hLr : (0:ℝ) < L := Nat.cast_pos.mpr hL₀
  have hNL : (N:ℝ)+1 ≤ L := by exact_mod_cast hL
  have hgain := gain_mono (A := r) (first_pos N) hNL (by norm_num [r]) w.P w.Q
  simp only [sub_zero]
  have hZgain : gain r w.P w.Q L ≤ Z := hgain.trans (by rw [hp,hq]; exact le_max_right _ _)
  let F := carrier (L:ℤ) (axis ω r 0 g)
  have hM : 0 ≤ projectedMass w.P L F := Transfer.proj_nn _ _ _
  have hght : 1 - ‖g‖/t ≤ 1 := sub_le_self _ (div_nonneg (norm_nonneg _) ht.le)
  have hg' : (1-‖g‖/t)*gain r w.P w.Q L*projectedMass w.P L F ≤
      gain r w.P w.Q L*projectedMass w.P L F :=
    mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (by unfold gain; positivity) hght) hM
  apply hg'.trans
  change gain r w.P w.Q L*projectedMass w.P L F ≤ A*Z
  by_cases hout : w.InRange r L
  · by_cases hj : J ≤ j
    · by_cases hlStar : (L:ℝ) ≤ lStar (h.P j)
      · have hgL : proj L g = g :=
          (congrArg (proj L) hg.2.2.symm).trans ((proj_embed hL.le g).trans hg.2.2)
        have hPL : h.P j ≤ L := by rw [← hp]; exact hout.lo
        have hm := hcentral j hj L hPL hlStar g hgL (hg.1.trans ht₀)
        rw [hp,hq]
        apply (mul_le_mul_of_nonneg_left hm (by unfold gain; positivity)).trans
        exact (h.central_score j (first_pos N) hNL hC₀.le).trans (hNon _ hNear hZ)
      · have hRange : w.InRange (r-0) L := by simpa using hout
        have hBound := Transfer.largest h.data hreg hRange hg.1 htS hg.2.2
        have hpL : proj L g = g :=
          (congrArg (proj L) hg.2.2.symm).trans ((proj_embed hL.le g).trans hg.2.2)
        have hu := (finite_prefix hreg hw (show 0 ≤ (0:ℝ) by norm_num) hL₀ (hg.1.trans htS) hpL).1
        have hm0 := ((mem_carrier hu.mem (by positivity) (L:ℤ)).restrict (by positivity : 0 ≤ (1/32:ℝ)/L)).1
        have hMass := projected_residue (L := L) hm0 hBound
        have hCurv := h.curvature_P w j he
        have hCurv₀ := (w.curvature_pos hw r).le
        have hAmp : t*(L:ℝ)*w.curvature r ≤ (L:ℝ)*(4*(h.P j:ℝ)^(0.495:ℝ)) := by
          calc
            _ ≤ (1*(L:ℝ))*(4*(h.P j:ℝ)^(0.495:ℝ)) :=
              mul_le_mul (mul_le_mul_of_nonneg_right ht₁ hLr.le) hCurv hCurv₀ (by positivity)
            _ = _ := by ring
        have hFarTerm := h.far_score j (le_of_not_ge hlStar)
        refine (mul_le_mul_of_nonneg_left hMass (by unfold gain; positivity)).trans ?_
        have hSum : gain r w.P w.Q L * (1+Real.sqrt (t*(L:ℝ)*w.curvature r)/w.P) ≤
            (1+2*(2:ℝ)^r)*Z := by
          rw [mul_add,mul_one,one_add_mul]
          apply add_le_add hZgain
          rw [hp,hq]
          refine (mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hAmp) (by positivity))
            (by unfold gain; positivity)).trans (hFarTerm.trans ?_)
          exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
        rw [mul_left_comm]
        exact (mul_le_mul_of_nonneg_left hSum hF.le).trans
          ((le_of_eq (by ring)).trans (hNon _ hFar hZ))
    · have hQQ : w.Q ≤ h.Q J := by
        rw [hq]
        exact KAM.II.den_mono hw (Nat.add_le_add_right (h.index_mono (le_of_not_ge hj)) 2)
      have hcount := w.projected_count h.data hreg htS hg.1 hg.2.2 hL
      have hcap : 2*(L:ℝ)/w.P+1 ≤ 2*(h.Q J:ℝ)+1 := by
        have hLP : (L:ℝ) ≤ h.Q J := Nat.cast_le.mpr (hLQ.trans hQQ)
        have hh := div_le_self (show 0 ≤ 2*(L:ℝ) by positivity) w.Pge
        linarith
      exact (mul_le_mul hZgain (hcount.trans hcap) hM hZ).trans
        ((le_of_eq (by ring)).trans (hNon _ hEarly hZ))
  · have ho := (w.outside h.data hL (by simpa using hout)).2
    simp only [sub_zero] at ho
    have hc := w.projected_count h.data hreg htS hg.1 hg.2.2 hL
    exact ((mul_le_mul_of_nonneg_left hc (by unfold gain; positivity)).trans
      (ho.trans (mul_le_mul_of_nonneg_left hρ hO.le))).trans
      ((le_of_eq (by ring)).trans (hNon _ hOut hZ))

end KAM.III.SparsePairs

