import KAM.III.ProfilePhaseForce
import KAM.III.ProfileForceFourier
import KAM.II.ColumnFlat

/-! The finite phase force with its exact physical Wiener price. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I KAM.I.Strip KAM.II Finset
open Wiener (X proj)

def phaseDisplacement (P : ℕ) (L : ℝ) (p : Phase) (k : ℤ) : ℂ :=
  if (P:ℤ) ∣ k then p.seq (k/(P:ℤ)) / (↑(2*Real.pi*L) : ℂ) else 0

theorem phaseDisplacement_row {P : ℕ} (hP : 0 < P) (L : ℝ) (p : Phase) (j : ℤ) :
    phaseDisplacement P L p (j*(P:ℤ)) = p.seq j / (↑(2*Real.pi*L) : ℂ) := by
  rw [phaseDisplacement,if_pos (dvd_mul_left _ _),Int.mul_ediv_cancel _ (by exact_mod_cast hP.ne')]

theorem phaseDisplacement_real (P : ℕ) (L : ℝ) (p : Phase) : RealSeq (phaseDisplacement P L p) := by
  intro k
  by_cases hk : (P:ℤ) ∣ k
  · rw [phaseDisplacement,phaseDisplacement,if_pos hk,if_pos (dvd_neg.mpr hk),
      Int.neg_ediv_of_dvd hk,p.real (k/(P:ℤ))]
    change star (p.seq (k/(P:ℤ))) / (↑(2*Real.pi*L) : ℂ) = star (_ / _)
    rw [star_div₀,Complex.star_def,Complex.conj_ofReal]
  · simp [phaseDisplacement,hk]

theorem phaseDisplacement_zero (P : ℕ) (L : ℝ) (p : Phase) : phaseDisplacement P L p 0=0 := by
  simp [phaseDisplacement,p.mean_zero]

theorem phaseDisplacement_support (P : ℕ) (L : ℝ) (p : Phase) {D : ℕ}
    (hdeg : ∀ j : ℤ, D < j.natAbs → p.seq j=0) (k : ℤ) (hk : P*D < k.natAbs) :
    phaseDisplacement P L p k=0 := by
  by_cases h : (P:ℤ) ∣ k
  · obtain ⟨j,rfl⟩ := h
    have hP : P ≠ 0 := by rintro rfl; simp at hk
    rw [mul_comm (P:ℤ),phaseDisplacement_row (Nat.pos_of_ne_zero hP),hdeg j,zero_div]
    rw [Int.natAbs_mul,Int.natAbs_natCast] at hk
    exact lt_of_not_ge (fun hN => (not_lt_of_ge (Nat.mul_le_mul_left P hN)) hk)
  · rw [phaseDisplacement,if_neg h]

theorem flat_delta_identity {ω : ℝ} (hw : Irrational ω) {v : Seq} (hv : v 0=0) :
    flat ω (Jet.delta ω v) = v := by
  funext k
  by_cases hk : k=0
  · rw [hk,flat,inverse_zero,hv]
  have hc : symbol ω k ≠ 0 := by
    apply norm_pos_iff.mp
    exact chord_pos hw hk
  have hc' : symbol (-ω) k ≠ 0 := by
    apply norm_pos_iff.mp
    rw [symbol_flip]
    exact chord_pos hw hk
  have hmul : wave k ω * wave k (-(ω:ℂ)) = 1 := by
    rw [← wave_translate,add_neg_cancel,wave_zero]
  have hsym : Jet.divisor ω k = -(symbol ω k*symbol (-ω) k) := by
    unfold Jet.divisor symbol
    push_cast
    linear_combination hmul
  simp only [flat,inverse,Bool.false_eq_true,if_false,if_true,solvePlus,solveMinus,
    Coeff.invertOffZero,Coeff.diagonal_apply,if_neg hk,Pi.neg_apply,Jet.delta_coeff,hsym]
  field_simp

theorem phase_force_pack {ω : ℝ} {P D : ℕ} {Q L : ℝ}
    (hP : 0 < P) (hQ : 0 < Q) (hL : Q ≤ L)
    (herr : err ω (P:ℤ) ≤ Q⁻¹) (p : Phase)
    (hdeg : ∀ j : ℤ, D < j.natAbs → p.seq j=0) :
    ∃ H : X, Jet.unpack r H = Jet.delta ω (phaseDisplacement P L p) ∧
      proj (P*D) H = H ∧ proj (P-1) H=0 ∧ ‖H‖ ≤ 2*Real.pi*(P:ℝ)^r/Q^3*p.cost := by
  let a := Jet.delta ω (phaseDisplacement P L p)
  let m (k : ℤ) := Wiener.weight r k * ‖a k‖
  have hm₀ (k : ℤ) : 0 ≤ m k := mul_nonneg (Wiener.weight_pos r k).le (norm_nonneg _)
  have hmZ (k : ℤ) (hk : ¬(P:ℤ) ∣ k) : m k=0 := by
    simp [m,a,Jet.delta_coeff,phaseDisplacement,hk]
  let B := 2*Real.pi*(P:ℝ)^r/Q^3
  have hM (j : ℤ) : m ((P:ℤ)*j) ≤ B*(Wiener.weight s j*‖p.seq j‖) := by
    unfold m a
    rw [mul_comm (P:ℤ),Jet.delta_coeff,phaseDisplacement_row hP,← mul_div_assoc]
    exact phase_force_weight hP hQ hL herr p j
  have H := sum_dilated_majorant hP hm₀ hmZ (p.weighted.mul_left B) (fun k =>
    mul_nonneg (by unfold B; positivity) (mul_nonneg (Wiener.weight_pos s k).le (norm_nonneg _))) hM
  have hMem : Wiener.Mem (Wiener.weight r) a := H.1
  have ha₀ : a 0=0 := by simp [a,Jet.delta_coeff,phaseDisplacement_zero]
  have haR : RealSeq a := by
    intro k
    unfold a
    rw [Jet.delta_coeff,Jet.delta_coeff,Jet.divisor_real,Jet.divisor_real,chord_neg,phaseDisplacement_real]
    simp
  let z := Wiener.pack (Wiener.weight_pos r) hMem
  have hz : z ∈ X := by
    change z 0=0 ∧ ∀ k, z (-k)=star (z k)
    refine ⟨by change ((Wiener.weight r 0:ℝ):ℂ)*a 0=0; rw [ha₀,mul_zero],?_⟩
    intro k
    change ((Wiener.weight r (-k):ℝ):ℂ)*a (-k)=star (((Wiener.weight r k:ℝ):ℂ)*a k)
    simp [Wiener.weight_neg,haR k]
  let x : X := ⟨z,hz⟩
  have hx : Jet.unpack r x=a := Wiener.coeff_pack (Wiener.weight_pos r) hMem
  have hRow (N : ℕ) (k : ℤ) : Jet.unpack r (proj N x) k = if k.natAbs ≤ N then a k else 0 := by
    have h : Jet.unpack r (proj N x) k = if k.natAbs ≤ N then Jet.unpack r x k else 0 :=
      Wiener.coeff_proj _ _ _ _
    rwa [hx] at h
  refine ⟨x,hx,?_,?_,?_⟩
  · apply Jet.unpack_inj r
    funext k
    rw [hRow,hx]
    split
    · rfl
    next hk => simp [a,Jet.delta_coeff,phaseDisplacement_support P L p hdeg k (lt_of_not_ge hk)]
  · apply Jet.unpack_inj r
    funext k
    rw [hRow,map_zero,Pi.zero_apply]
    split
    next hk =>
      by_cases h : (P:ℤ) ∣ k
      · obtain ⟨j,rfl⟩ := h
        by_cases hj : j=0
        · simpa [hj] using ha₀
        · have H : P ≤ P*j.natAbs := by
            simpa using Nat.mul_le_mul_left P (Nat.one_le_iff_ne_zero.mpr (by simpa using hj))
          rw [Int.natAbs_mul,Int.natAbs_natCast] at hk
          omega
      · simp [a,Jet.delta_coeff,phaseDisplacement,h]
    · rfl
  · rw [Jet.unpack_norm r,hx,Wiener.size]
    exact H.2.trans_eq (tsum_mul_left)

end KAM.III.Profile
