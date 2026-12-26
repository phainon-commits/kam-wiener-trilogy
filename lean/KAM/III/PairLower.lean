import KAM.III.PairProjection

noncomputable section
namespace KAM.III.SparsePairs
open KAM.I KAM.II
variable {ω : ℝ} {hw : Irrational ω} (h : SparsePairs hw)

def lowerCompare : ℝ :=
  max (max 1 (CF.tailCost r))
    (max (2*CF.tailCost r) (max (max 4 ((2:ℝ)^r)*CF.tailCost r)
      (max (8^(r+1:ℝ)) 4 * (2*Real.pi)^2)))

theorem lowerCompare_pos : 0 < lowerCompare :=
  zero_lt_one.trans_le ((le_max_left _ _).trans (le_max_left _ _))

theorem U_late_rho (j N : ℕ) {t : ℝ} (ht : t ≤ 1/4)
    (hk : (h.U j:ℝ) ≤ (N:ℝ)+1) (hq : (N:ℝ)+1 ≤ h.P j)
    (h8 : (h.P j:ℝ) ≤ 8*((N:ℝ)+1)) :
    envelope hw ((N:ℝ)+1) t ≤ max (8^(r+1:ℝ)) 4*(2*Real.pi)^2*rho ω r N := by
  have hb := Fixed.block_future hw h.data (n := h.index j) (show (N:ℝ)+1 ≤ Fixed.Q hw (h.index j) from hq)
  simp only [sub_zero] at hb
  rw [h.envelope_block (first_pos N) ht (n := h.index j) hk hq]
  have hU := h.gain_U_late j ht hk hq h8
  have hs := h.star_U j
  have hW := (CF.pair hw (h.index j+1)).W_pos r
  have hl := mul_le_mul_of_nonneg_left (hs.1.trans hb)
    (show 0 ≤ max (8^(r+1:ℝ)) 4 from (by norm_num : (0:ℝ)≤4).trans (le_max_right _ _))
  rw [← mul_assoc] at hl
  exact (max_le
    (hU.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hW.le))
    (hs.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hW.le))).trans hl

include h in
theorem envelope_lower_compare {N : ℕ} (w : Window ω N) {t : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1/4) :
    envelope hw ((N:ℝ)+1) t ≤ lowerCompare*w.envelope r t (w.baseWeight r) := by
  let k : ℝ := (N:ℝ)+1
  have hbase := w.rho_envelope r t (w.baseWeight r)
  have hρ : 0 ≤ rho ω r N := by simpa using (h.data.rho_pos N).le
  have hbpos := hρ.trans hbase
  have hLC := lowerCompare_pos.le
  obtain ⟨d,hd,hd'⟩ := CF.bracket hw (show 1 ≤ N+1 by omega)
  have hid : 1 ≤ d := by
    by_contra! hh
    have he : d=0 := by omega
    rw [he,show 0+1=1 by decide,h.initial] at hd'
    omega
  have hp : Fixed.P hw d ≤ k := by
    simpa [k,Fixed.P,Fixed.Q] using (Nat.cast_le.mpr hd : (CF.den hw d:ℝ) ≤ ((N+1:ℕ):ℝ))
  have hq : k ≤ Fixed.Q hw d := by
    simpa [k,Fixed.P,Fixed.Q] using (Nat.cast_le.mpr hd'.le : ((N+1:ℕ):ℝ) ≤ (CF.den hw (d+1):ℝ))
  by_cases hex : ∃ j, d=h.index j ∨ d=h.index j+1
  · obtain ⟨j,hj|hj⟩ := hex
    · subst d
      by_cases he : 8*(N+1) < h.P j
      · obtain ⟨_,i,hi⟩ := w.genuine
        have hwi := w.lo
        have hwi' := w.hi
        rw [hi] at hwi hwi'
        have hD : h.U j ≤ 8*(N+1) := hd.trans (by omega)
        have hEq := bracket_unique hwi hwi' hD he
        rw [hEq] at hi
        exact (h.U_envelopes w hi ht ht' hp).1.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) hbpos)
      have he' : (h.P j:ℝ) ≤ 8*((N:ℝ)+1) := by
        exact_mod_cast (le_of_not_gt he)
      apply (h.U_late_rho j N ht' hp hq he').trans
      exact mul_le_mul (le_max_of_le_right (le_max_of_le_right (le_max_right _ _))) hbase hρ hLC
    · subst d
      have hh := (h.second_range j ht ht' hp hq).2
      have hh' := (h.second_range j (by norm_num : (0:ℝ)≤0) (by norm_num : (0:ℝ)≤1/4) hp hq).1
      have he := hh'.trans (h.rho_envelope N).2
      apply hh.trans
      calc
        _ ≤ max 4 ((2:ℝ)^r)*(CF.tailCost r*rho ω r N) :=
          mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ max 4 ((2:ℝ)^r))
        _ = _ * rho ω r N := by ring
        _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_of_le_right (le_max_left _ _))) hbase hρ hLC
  · have hQ := h.ordinary_successor d hid
      (fun j => ⟨fun hh => hex ⟨j,Or.inl hh⟩,fun hh => hex ⟨j,Or.inr hh⟩⟩)
    have he := h.ordinary_envelope ht' hp hq hQ
    apply he.trans
    calc
      _ ≤ 2*(CF.tailCost r*rho ω r N) :=
        mul_le_mul_of_nonneg_left (h.rho_envelope N).2 (by norm_num)
      _ = (2*CF.tailCost r)*rho ω r N := by ring
      _ ≤ _ := mul_le_mul (le_max_of_le_right (le_max_left _ _)) hbase hρ hLC

end KAM.III.SparsePairs
