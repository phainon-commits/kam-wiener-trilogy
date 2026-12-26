import KAM.III.ProfileAttainment
import KAM.III.ProfileContinuity

/-! A finite degree bound from exact removal of one real Fourier pair. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip MeasureTheory Set
open scoped ComplexConjugate

def pair (j k : ℤ) : Prop := k = j ∨ k = -j

instance (j k : ℤ) : Decidable (pair j k) := inferInstanceAs (Decidable (_ = _ ∨ _ = _))

def pairSize (p : Phase) (j : ℤ) : ℝ := ∑' k, if pair j k then ‖p.seq k‖ else 0

def dropSeq (p : Phase) (j k : ℤ) : ℂ := if pair j k then 0 else p.seq k

theorem pair_neg (j k : ℤ) : pair j (-k) ↔ pair j k := by unfold pair; omega

theorem pair_weight {j k : ℤ} (h : pair j k) :
    KAM.I.Wiener.weight s k = KAM.I.Wiener.weight s j := by
  rcases h with h|h
  · rw [h]
  · rw [h,KAM.I.Wiener.weight_neg]

def dropPair (p : Phase) (j : ℤ) : Phase where
  seq := dropSeq p j
  weighted := p.weighted.of_nonneg_of_le
    (fun k => mul_nonneg (KAM.I.Wiener.weight_pos s k).le (norm_nonneg _)) (fun k => by
      unfold dropSeq
      split
      · rw [norm_zero,mul_zero]
        exact mul_nonneg (KAM.I.Wiener.weight_pos s k).le (norm_nonneg _)
      · exact le_rfl)
  real := fun k => by
    unfold dropSeq
    by_cases h : pair j k
    · rw [if_pos h, if_pos ((pair_neg j k).mpr h),map_zero]
    · rw [if_neg h, if_neg (fun h' => h ((pair_neg j k).mp h')),p.real]
  mean_zero := by simp [dropSeq,p.mean_zero]

theorem pairSize_summable (p : Phase) (j : ℤ) :
    Summable (fun k => if pair j k then ‖p.seq k‖ else 0) := by
  refine p.absSummable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
  · split <;> positivity
  · split
    · exact le_rfl
    · exact norm_nonneg _

theorem pairSize_pos (p : Phase) {j : ℤ} (hj : p.seq j ≠ 0) : 0 < pairSize p j := by
  have h := (pairSize_summable p j).le_tsum j (fun k _ => by split <;> positivity)
  change (if pair j j then ‖p.seq j‖ else 0) ≤ pairSize p j at h
  rw [if_pos (show pair j j from Or.inl rfl)] at h
  exact (norm_pos_iff.mpr hj).trans_le h

theorem dropPair_cost (p : Phase) (j : ℤ) :
    (dropPair p j).cost + KAM.I.Wiener.weight s j * pairSize p j = p.cost := by
  let wj := KAM.I.Wiener.weight s j
  have he (k : ℤ) :
      KAM.I.Wiener.weight s k * ‖(dropPair p j).seq k‖ +
        wj*(if pair j k then ‖p.seq k‖ else 0) = KAM.I.Wiener.weight s k*‖p.seq k‖ := by
    change _ * ‖dropSeq p j k‖ + _ = _
    unfold dropSeq
    by_cases h : pair j k
    · rw [if_pos h,if_pos h,norm_zero,mul_zero,zero_add,pair_weight h]
    · rw [if_neg h,if_neg h,mul_zero,add_zero]
  have hp : Summable (fun k => KAM.I.Wiener.weight s k * ‖(dropPair p j).seq k‖) :=
    (dropPair p j).weighted
  have hs := (pairSize_summable p j).mul_left wj
  unfold Phase.cost KAM.I.Wiener.size pairSize
  rw [← tsum_mul_left, ← Summable.tsum_add hp hs]
  exact tsum_congr he

theorem dropPair_diff (p : Phase) (j : ℤ) (x : ℝ) :
    |p.val x-(dropPair p j).val x| ≤ pairSize p j := by
  let q := dropPair p j
  let f := fun k => p.seq k*wave k x
  let g := fun k => q.seq k*wave k x
  have hf : Summable f := (p.stripMem.terms (z:=x) (by simp)).of_norm
  have hg : Summable g := (q.stripMem.terms (z:=x) (by simp)).of_norm
  have he (k : ℤ) : ‖f k-g k‖ = if pair j k then ‖p.seq k‖ else 0 := by
    unfold f g q dropPair
    dsimp only
    unfold dropSeq
    by_cases h : pair j k
    · simp [h,wave_real]
    · simp [h]
  have hs : Summable (fun k => ‖f k-g k‖) := by simpa only [he] using pairSize_summable p j
  change |(∑' k, f k).re - (∑' k, g k).re| ≤ _
  rw [← Complex.sub_re, ← Summable.tsum_sub hf hg]
  exact (Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hs).trans_eq (tsum_congr he))

theorem radians_lipschitz (x y : ℝ) :
    ‖Complex.exp ((x:ℂ)*Complex.I)-Complex.exp ((y:ℂ)*Complex.I)‖ ≤ |x-y| := by
  let f : ℝ → ℂ := fun t => Complex.exp ((t:ℂ)*Complex.I)
  have hf (t : ℝ) : HasDerivAt f (f t*Complex.I) t := by
    convert (((hasDerivAt_id t).ofReal_comp).mul_const Complex.I).cexp using 1 <;> first | rfl | simp only [Complex.ofReal_one,one_mul,id_eq,f]
  have hnorm (t : ℝ) : ‖f t‖ = 1 := by simp [f,Complex.norm_exp]
  have h := (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (C:=(1:ℝ)) (fun t _ => (hf t).hasDerivWithinAt)
    (fun t _ => by simp [hnorm]) (mem_univ y) (mem_univ x)
  simpa [f,Real.norm_eq_abs] using h

theorem B_drop_control (p : Phase) (b j : ℤ) :
    B b p ≤ B b (dropPair p j) + mass * pairSize p j := by
  let q := dropPair p j
  have hcont (v : Phase) : Continuous (phaseExp v) :=
    Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp v.continuous).mul continuous_const)
  have hd (k : ℤ) : ‖unitCoeff (phaseExp p) k - unitCoeff (phaseExp q) k‖ ≤ pairSize p j := by
    exact coeff_perturb (hcont p) (hcont q) _ (fun x =>
      (radians_lipschitz (p.val x) (q.val x)).trans (dropPair_diff p j x)) k
  have he (k : ℤ) : w k*‖unitCoeff (phaseExp p) (k-b)‖ ≤
      w k*‖unitCoeff (phaseExp q) (k-b)‖ + w k*pairSize p j := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (weight_nonneg k)
    linarith only [hd (k-b), norm_sub_norm_le (unitCoeff (phaseExp p) (k-b))
      (unitCoeff (phaseExp q) (k-b))]
  have hs (v : Phase) : Summable (fun k => w k*‖unitCoeff (phaseExp v) (k-b)‖) := by
    have hdom (k : ℤ) : w k*‖unitCoeff (phaseExp v) (k-b)‖ ≤ w k := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (coeff_bound (f:=phaseExp v) (fun x => (phaseExp_norm v x).le) (k-b)) (weight_nonneg k)
    exact weight_summable.of_nonneg_of_le (fun k => mul_nonneg (weight_nonneg k) (norm_nonneg _)) hdom
  have h := (hs p).tsum_le_tsum he ((hs q).add (weight_summable.mul_right (pairSize p j)))
  rw [Summable.tsum_add (hs q) (weight_summable.mul_right (pairSize p j)),tsum_mul_right] at h
  exact h

theorem optimizer_degree_coarse {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase)
    (hmax : C T = objective T b p) (j : ℤ) (hj : p.seq j ≠ 0) :
    KAM.I.Wiener.weight s j ≤ (T*mass)/(2*Real.pi*W) := by
  let q := dropPair p j
  let d := pairSize p j
  let F := KAM.I.Wiener.weight s j
  let a := 2*Real.pi/T
  have hd : 0 < d := pairSize_pos p hj
  have hF : 0 < F := KAM.I.Wiener.weight_pos s j
  have ha : 0 < a := by dsimp [a]; positivity
  have hW : 0 < W := (by norm_num : 0 < (6.85:ℝ)).trans_le peak_lower
  have hp : W ≤ objective T b p := by rw [← hmax]; exact W_le_C hT.le
  have hp' := feasible_cap hT b p hp
  have hc : q.cost+F*d = p.cost := dropPair_cost p j
  have hc' : q.cost ≤ cap T := by linarith [mul_nonneg hF.le hd.le]
  have hb : B b p ≤ B b q+mass*d := B_drop_control p b j
  have hpen (v : Phase) (hv : v.cost ≤ cap T) : penalty T v.cost = 1-a*v.cost := by
    unfold cap at hv
    have hv' := (le_div_iff₀ (show 0 < 2*Real.pi by positivity)).1 hv
    have hpv : a*v.cost ≤ 1 := by
      dsimp [a]
      rw [div_mul_eq_mul_div]
      exact (div_le_one₀ hT).2 (by linarith)
    unfold penalty a
    have he : 2*Real.pi*v.cost/T = (2*Real.pi/T)*v.cost := by ring
    rw [he,max_eq_left (sub_nonneg.mpr hpv)]
  have hrel : penalty T q.cost = penalty T p.cost+a*(F*d) := by
    rw [hpen q hc',hpen p hp',← hc]
    ring
  have hopt := objective_le hT b q
  rw [hmax] at hopt
  unfold objective at hopt hp
  have hcomp := mul_le_mul_of_nonneg_left hb (penalty_nonneg T q.cost)
  have hB : W ≤ B b p :=
    hp.trans ((mul_le_mul_of_nonneg_right (penalty_le_one hT p.cost_nonneg) (B_nonneg b p)).trans_eq (one_mul _))
  have hΔ : a*(F*d)*B b p ≤ mass*d := by
    have h := mul_le_mul_of_nonneg_right (penalty_le_one hT q.cost_nonneg) (mul_nonneg mass_nonneg hd.le)
    have hmul := congrArg (fun t : ℝ => t*B b p) hrel
    nlinarith only [hopt,hcomp,hmul,h]
  have hP : a*F*W ≤ mass := by
    have h := mul_le_mul_of_nonneg_left hB (show 0 ≤ a*(F*d) by positivity)
    apply (mul_le_mul_iff_left₀ hd).mp
    nlinarith only [hΔ,h]
  change F ≤ _
  apply (le_div_iff₀ (by positivity : 0 < 2*Real.pi*W)).2
  have he := (mul_le_mul_iff_left₀ hT).2 hP
  dsimp [a] at he
  convert he using 1
  · field_simp [hT.ne']
  · ring

theorem profile_has_polynomial_maximizer {T : ℝ} (hT : 0 < T) :
    ∃ (b : ℤ) (p : Phase) (D : ℕ), C T = objective T b p ∧
      ∀ j : ℤ, D < j.natAbs → p.seq j = 0 := by
  obtain ⟨b,p,_,_,hp⟩ := profile_attained hT
  let c := (T*mass)/(2*Real.pi*W)
  let D : ℕ := ⌈c⌉₊
  refine ⟨b,p,D,hp,fun j hj => ?_⟩
  by_contra hn
  have h := (phase_weight_one j).trans (optimizer_degree_coarse hT b p hp j hn)
  have hc : c ≤ (D:ℝ) := Nat.le_ceil _
  have hd' : (D:ℝ) < |(j:ℝ)| := by
    have hh : (D:ℤ) < (j.natAbs:ℤ) := by exact_mod_cast hj
    rw [Int.natCast_natAbs] at hh
    exact_mod_cast hh
  exact (not_lt_of_ge (h.trans hc)) hd'

end KAM.III.Profile
