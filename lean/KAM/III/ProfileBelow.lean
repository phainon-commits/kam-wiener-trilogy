import KAM.III.ProfileCentral
import KAM.III.ProfileLocalization

/-! A direct upper bound on the objective up to the first onset. -/
noncomputable section
namespace KAM.III.Profile
open MeasureTheory Set

theorem weight_left {j : ℤ} (hj : j ≤ 0) : w j ≤ w 0 := by
  have h : (j:ℝ) ≤ 0 := by exact_mod_cast hj
  have hp := golden_bounds.1
  have hG : 0 < golden := by linarith
  have hD : golden ≤ |(j:ℝ)-golden| := by
    rw [abs_of_nonpos (by linarith : (j:ℝ)-golden ≤ 0)]
    linarith
  simpa [w] using weight_interval_upper j hG hD

theorem weight_right {j : ℤ} (hj : 2 ≤ j) : w j ≤ w 2 := by
  have h : (2:ℝ) ≤ (j:ℝ) := by exact_mod_cast hj
  have hp := golden_bounds.2
  have hG : 0 < 2-golden := by linarith
  have hD : 2-golden ≤ |(j:ℝ)-golden| := by
    rw [abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-golden)]
    linarith
  exact weight_interval_upper j hG hD

theorem phase_linear_weight (p : Phase) :
    (∑' j : ℤ, w j*‖p.seq (j-1)‖) ≤ initialSlope*p.cost := by
  let g : ℤ → ℝ := fun j => ‖p.seq j‖
  let f : ℤ → ℝ := fun j => w (j+1)*g j
  let gn : ℕ → ℝ := fun n => g ((n:ℤ)+1)
  have hg : Summable g := p.absSummable
  have hgn : Summable gn := hg.comp_injective (fun (i j : ℕ) (h : (i:ℤ)+1=(j:ℤ)+1) => by omega)
  have hgE : Function.Even g := fun j => by unfold g; rw [p.real,Complex.norm_conj]
  have hfdom (j : ℤ) : f j ≤ W*g j := mul_le_mul_of_nonneg_right (w_peak _) (norm_nonneg _)
  have hf : Summable f := (hg.mul_left W).of_nonneg_of_le (fun _ =>
      mul_nonneg (weight_nonneg _) (norm_nonneg _)) hfdom
  have hfp : Summable (fun n : ℕ => f (n:ℤ)) := hf.comp_injective Nat.cast_injective
  have hfn : Summable (fun n : ℕ => f (-((n:ℤ)+1))) :=
    hf.comp_injective (fun (i j : ℕ) (h : -((i:ℤ)+1)=-((j:ℤ)+1)) => by omega)
  have hpos : (∑' n : ℕ, f (n:ℤ)) ≤ w 2*(∑' n, gn n) := by
    rw [hfp.tsum_eq_zero_add]
    have h0 : f 0=0 := by simp [f,g,p.mean_zero]
    rw [Nat.cast_zero,h0,zero_add,← tsum_mul_left]
    apply (hf.comp_injective (fun (i j : ℕ) (h : ((i+1:ℕ):ℤ)=((j+1:ℕ):ℤ)) => by omega)).tsum_le_tsum
      _ (hgn.mul_left _)
    intro n
    change w (((n+1:ℕ):ℤ)+1)*g ((n+1:ℕ):ℤ) ≤ w 2*g ((n:ℤ)+1)
    push_cast
    exact mul_le_mul_of_nonneg_right (weight_right (by omega)) (norm_nonneg _)
  have hneg : (∑' n : ℕ, f (-((n:ℤ)+1))) ≤ w 0*(∑' n, gn n) := by
    rw [← tsum_mul_left]
    apply hfn.tsum_le_tsum _ (hgn.mul_left _)
    intro n
    unfold f gn
    rw [hgE]
    exact mul_le_mul_of_nonneg_right (weight_left (by omega)) (norm_nonneg _)
  have hg_twice : (∑' j, g j) = 2*(∑' n, gn n) := by
    rw [tsum_int_eq_zero_add_two_mul_tsum_pnat hgE hg]
    have hg0 : g 0 = 0 := by simp [g,p.mean_zero]
    rw [hg0,zero_add,two_nsmul]
    have hh : (∑' n : ℕ+, g (n:ℕ)) = ∑' n, gn n := by
      rw [tsum_pnat_eq_tsum_succ (f:=fun n : ℕ => g (n:ℤ))]
      simp only [Nat.cast_succ,gn]
    rw [hh]
    ring
  have hgcost : (∑' j, g j) ≤ p.cost := by
    apply hg.tsum_le_tsum _ p.weighted
    intro j
    exact le_mul_of_one_le_left (norm_nonneg _) (KAM.I.Wiener.weight_ge_one (by norm_num [s,KAM.III.r]) _)
  have hreindex : (∑' j : ℤ, w j*‖p.seq (j-1)‖) = ∑' j, f j := by
    let e : ℤ ≃ ℤ := Equiv.addRight 1
    rw [← e.tsum_eq (fun j => w j*‖p.seq (j-1)‖)]
    apply tsum_congr
    intro j
    change w (j+1)*‖p.seq (j+1-1)‖ = f j
    simp [f,g]
  rw [hreindex,tsum_of_nat_of_neg_add_one hfp hfn]
  rw [hg_twice] at hgcost
  have hh := mul_le_mul_of_nonneg_left hgcost initialSlope_pos.le
  unfold initialSlope at hh ⊢
  nlinarith only [hpos,hneg,hh]

theorem B_one_tangent (p : Phase) (h : p.cost ≤ 1/2) : B 1 p ≤ W+initialSlope*p.cost := by
  let q := phaseSquare p
  let c := 1-(13/32)*q
  let a := fun j : ℤ => if j=1 then W*c else 0
  let g := fun j : ℤ => w j*‖p.seq (j-1)‖
  let r := fun j : ℤ => (if j=1 then 0 else w j)*(q/2)
  have hpoint (j : ℤ) :
      w j*‖unitCoeff (phaseExp p) (j-1)‖ ≤ a j+g j+r j := by
    by_cases hj : j=1
    · subst j
      have hC := mul_le_mul_of_nonneg_left (coeff_zero_small p h) (weight_nonneg 1)
      simpa [a,g,r,c,q,p.mean_zero,W] using hC
    · have hj' : j-1 ≠ 0 := by omega
      have he := coeff_half p (j-1)
      rw [if_neg hj',zero_add] at he
      have hnorm := norm_sub_norm_le (unitCoeff (phaseExp p) (j-1)) (p.seq (j-1)*Complex.I)
      have hE : ‖unitCoeff (phaseExp p) (j-1)‖ ≤ ‖p.seq (j-1)‖+q/2 := by
        simp only [norm_mul,Complex.norm_I,mul_one] at hnorm
        linarith only [hnorm,he]
      simpa [a,g,r,hj,mul_add] using mul_le_mul_of_nonneg_left hE (weight_nonneg j)
  have ha : Summable a :=
    summable_of_ne_finset_zero (s:=({1}:Finset ℤ)) (fun j hj => if_neg (by simpa using hj))
  have hMass : ∀ j : ℤ, ‖p.seq (j-1)‖ ≤ p.cost := by
    intro j
    have hh := p.weighted.le_tsum (j-1) (fun i _ =>
      mul_nonneg (KAM.I.Wiener.weight_pos s i).le (norm_nonneg _))
    have hi : 1 ≤ KAM.I.Wiener.weight s (j-1) :=
      KAM.I.Wiener.weight_ge_one (r:=s) (by norm_num [s,KAM.III.r]) _
    exact (le_mul_of_one_le_left (norm_nonneg _) hi).trans hh
  have hg : Summable g := (weight_summable.mul_right p.cost).of_nonneg_of_le
    (fun i => mul_nonneg (weight_nonneg _) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_left (hMass i) (weight_nonneg i))
  have htail : Summable (fun j : ℤ => if j=1 then 0 else w j) :=
    weight_summable.of_nonneg_of_le (fun j => by split <;> first | exact le_rfl | exact weight_nonneg _)
      (fun j => by split <;> first | exact le_rfl | exact weight_nonneg _)
  have hr : Summable r := htail.mul_right (q/2)
  have hb : Summable (fun j => w j*‖unitCoeff (phaseExp p) (j-1)‖) := by
    refine weight_summable.of_nonneg_of_le (fun j => mul_nonneg (weight_nonneg _) (norm_nonneg _)) ?_
    intro j
    simpa only [mul_one] using mul_le_mul_of_nonneg_left
      (coeff_bound (f:=phaseExp p) (fun x => (phaseExp_norm p x).le) (j-1)) (weight_nonneg j)
  have hsum := hb.tsum_le_tsum hpoint ((ha.add hg).add hr)
  rw [Summable.tsum_add (ha.add hg) hr,Summable.tsum_add ha hg,
    tsum_eq_single (f:=a) 1 (fun j hj => if_neg hj)] at hsum
  have hr' : (∑' j, r j) = (mass-W)*(q/2) := by
    unfold r
    rw [tsum_mul_right]
    have he := weight_summable.tsum_eq_add_tsum_ite 1
    change mass = W + _ at he
    rw [show (∑' j : ℤ, (if j=1 then 0 else w j)) = mass-W by linarith]
  rw [hr'] at hsum
  have hmass' : (mass-W)/2 ≤ (13/32)*W := by linarith only [mass_lt,peak_lower]
  have hq : 0 ≤ q := phaseSquare_nonneg p
  have hdiff := mul_le_mul_of_nonneg_right hmass' hq
  have hg' := phase_linear_weight p
  change ∑' j, g j ≤ _ at hg'
  change B 1 p ≤ W*c+(∑' j, g j)+(mass-W)*(q/2) at hsum
  dsimp [c] at hsum
  nlinarith only [hsum,hg',hdiff]

theorem below_onset {T : ℝ} (hT : 0 < T) (hTc : T ≤ onset) : C T = W := by
  obtain ⟨b,p,_,_,h⟩ := profile_attained hT
  have hobj : W ≤ objective T b p := by rw [← h]; exact W_le_C hT.le
  obtain ⟨rfl,hcost⟩ := localized_onset hT hTc b p hobj
  have hcap := feasible_cap hT 1 p hobj
  have hs : 2*Real.pi*p.cost/T ≤ 1 := by
    apply (div_le_one₀ hT).2
    rw [mul_comm (2*Real.pi) p.cost]
    exact (le_div_iff₀ (by positivity : 0 < 2*Real.pi)).1 hcap
  have ha : initialSlope ≤ (2*Real.pi/T)*W := by
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ hT).2
    rw [mul_comm initialSlope T]
    exact (le_div_iff₀ initialSlope_pos).1 hTc
  rw [h]
  apply le_antisymm _ hobj
  unfold objective penalty
  rw [max_eq_left (sub_nonneg.mpr hs)]
  refine (mul_le_mul_of_nonneg_left (B_one_tangent p hcost.le) (sub_nonneg.mpr hs)).trans ?_
  have hh := mul_le_mul_of_nonneg_right ha p.cost_nonneg
  have hh' : 0 ≤ (2*Real.pi/T)*initialSlope*p.cost^2 :=
    mul_nonneg (mul_nonneg (by positivity) initialSlope_pos.le) (sq_nonneg _)
  rw [show 2*Real.pi*p.cost/T = (2*Real.pi/T)*p.cost by ring]
  nlinarith only [hh,hh']

theorem profile_onset_iff {T : ℝ} (hT : 0 ≤ T) : C T = W ↔ T ≤ onset := by
  constructor
  · intro h
    by_contra hc
    have hpos : 0 < T := by
      have hp : 0 ≤ onset := div_nonneg (mul_nonneg (by positivity) (weight_nonneg _)) initialSlope_pos.le
      exact hp.trans_lt (lt_of_not_ge hc)
    exact (ne_of_lt (above_onset hpos (lt_of_not_ge hc))) h.symm
  · intro h
    rcases hT.eq_or_lt with he|he
    · rw [← he,C,if_pos rfl]
    · exact below_onset he h

end KAM.III.Profile
