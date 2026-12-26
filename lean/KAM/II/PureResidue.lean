import KAM.II.PureCarrier

noncomputable section
namespace KAM.II.Pure
open I I.Strip

theorem gcd_index (P q : ℕ) (hP : 0 < P) :
    0 < P / Nat.gcd P q ∧ ((P / Nat.gcd P q : ℕ):ℝ) =
      (P:ℝ)/(Nat.gcd P q:ℝ) := by
  have hD := Nat.gcd_dvd_left P q
  have hpos : 0 < Nat.gcd P q := Nat.gcd_pos_of_pos_left q hP
  have hd : Nat.gcd P q ≤ P := Nat.le_of_dvd hP hD
  exact ⟨Nat.div_pos hd hpos, Nat.cast_div hD (by exact_mod_cast hpos.ne')⟩

theorem shifted_residues {P : ℕ} (hP : 0 < P) (q : ℕ) (L n n₀ b : ℤ)
    (h : (L+(q:ℤ)*n) ≡ b [ZMOD (P:ℤ)])
    (h₀ : (L+(q:ℤ)*n₀) ≡ b [ZMOD (P:ℤ)]) :
    n ≡ n₀ [ZMOD ((P/Nat.gcd P q : ℕ):ℤ)] := by
  have he := Int.ModEq.add_left_cancel' L (h.trans h₀.symm)
  simpa only [Int.natCast_div, Int.gcd_def, Int.natAbs_natCast] using
    Int.ModEq.cancel_left_div_gcd (by exact_mod_cast hP : (0:ℤ) < P) he

theorem progression_bound (ψ d dd : ℝ → ℝ) (K : ℝ) {q P : ℕ} (hP : 0 < P)
    (hK : 0 ≤ K) (hp : ∀ x, HasDerivAt ψ (d x) x) (hd : ∀ x, HasDerivAt d (dd x) x)
    (hdd : Continuous dd) (hcurv : ∀ x, |dd x| ≤ K)
    (hper : Function.Periodic (fun x => Packet.waveR (ψ x)) 1) (L b : ℤ) :
    (∑' j : ℤ, if (L+(q:ℤ)*j)%(P:ℤ)=b%(P:ℤ) then ‖Packet.packetFourier ψ j‖ else 0) ≤
      Packet.residueConst * (1 + ((Nat.gcd P q:ℝ)/P)*Real.sqrt K) := by
  let M := P / Nat.gcd P q
  obtain ⟨hM, hMcast⟩ := gcd_index P q hP
  by_cases hex : ∃ j₀ : ℤ, (L+(q:ℤ)*j₀)%(P:ℤ)=b%(P:ℤ)
  · obtain ⟨j₀,hj₀⟩ := hex
    have hs := (Packet.phase_residue_bound ψ d dd K M j₀ hM hK hp hd hdd hcurv hper).1
    have hb := (Packet.phase_residue_bound ψ d dd K M j₀ hM hK hp hd hdd hcurv hper).2
    let F : ℤ → ℝ := fun j => if (L+(q:ℤ)*j)%(P:ℤ)=b%(P:ℤ) then ‖Packet.packetFourier ψ j‖ else 0
    let G : ℤ → ℝ := fun j => if j%(M:ℤ)=j₀%(M:ℤ) then ‖Packet.packetFourier ψ j‖ else 0
    have hG (j : ℤ) : 0 ≤ G j := by unfold G; split <;> positivity
    have hGF (j : ℤ) : F j ≤ G j := by
      unfold F
      split
      · rename_i hh
        rw [show G j = ‖Packet.packetFourier ψ j‖ by
          unfold G
          exact if_pos (shifted_residues hP q L j j₀ b hh hj₀)]
      · exact hG j
    have htG : (∑' j, G j) ≤ Packet.residueConst * (1+Real.sqrt K/(M:ℝ)) := by
      simpa only [G, Packet.tsum_residue M hM j₀] using hb
    have hGS : Summable G := by
      have hfull := (Packet.phase_residue_bound ψ d dd K 1 0 (by decide)
        hK hp hd hdd hcurv hper).1
      have hfull' : Summable (fun j : ℤ => ‖Packet.packetFourier ψ j‖) := by simpa using hfull
      apply hfull'.of_nonneg_of_le hG
      intro j
      unfold G
      split
      · rfl
      · exact norm_nonneg _
    have hFS : Summable F := hGS.of_nonneg_of_le (fun j => by unfold F; split <;> positivity) hGF
    apply (hFS.tsum_le_tsum hGF hGS).trans (htG.trans_eq ?_)
    have hP' : (0:ℝ) < P := Nat.cast_pos.mpr hP
    have hg' : (0:ℝ) < Nat.gcd P q := Nat.cast_pos.mpr (Nat.gcd_pos_of_pos_left q hP)
    congr 1
    change 1+Real.sqrt K/((P/Nat.gcd P q : ℕ):ℝ) = _
    rw [hMcast]
    field_simp [hP'.ne',hg'.ne']
  · have hF (j : ℤ) : (if (L+(q:ℤ)*j)%(P:ℤ)=b%(P:ℤ) then ‖Packet.packetFourier ψ j‖ else 0) = 0 :=
      if_neg (fun hj => hex ⟨j,hj⟩)
    simp_rw [hF,tsum_zero]
    have := Packet.residueConst_pos
    positivity

theorem carrier_residue (q P : ℕ) (hq : 0 < q) (_hP : 0 < P) (L : ℕ)
    (U : Seq) (ψ : ℝ → ℝ) (B : ℝ)
    (hr : ∀ i : ℤ, carrier (L:ℤ) U i =
      if (q:ℤ) ∣ i-(L:ℤ) then Packet.packetFourier ψ ((i-(L:ℤ))/(q:ℤ)) else 0)
    (hB : ∀ b : ℤ,
      (∑' j : ℤ, if ((L:ℤ)+(q:ℤ)*j)%(P:ℤ)=b%(P:ℤ) then ‖Packet.packetFourier ψ j‖ else 0) ≤ B) :
    ResidueBound P (carrier (L:ℤ) U) B := by
  intro b
  have hq' : (q:ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hf (i : ℤ) :
      (if i%(P:ℤ)=b%(P:ℤ) then ‖carrier (L:ℤ) U i‖ else 0) =
      if i%(q:ℤ)=(L:ℤ)%(q:ℤ) then
        (if i%(P:ℤ)=b%(P:ℤ) then ‖Packet.packetFourier ψ ((i-(L:ℤ))/(q:ℤ))‖ else 0)
        else 0 := by
    have hC : (i%(q:ℤ)=(L:ℤ)%(q:ℤ)) ↔ (q:ℤ) ∣ i-(L:ℤ) :=
      ⟨fun hh => Int.modEq_iff_dvd.mp (Eq.symm hh),
        fun hh => (Int.modEq_iff_dvd.mpr hh).symm⟩
    by_cases H : (q:ℤ) ∣ i-(L:ℤ)
    · simp only [hr, if_pos H, if_pos (hC.mpr H)]
    · rw [hr, if_neg H, if_neg (fun h => H (hC.mp h))]
      split <;> simp
  simp_rw [hf, Packet.tsum_residue q hq (L:ℤ)]
  simpa only [add_sub_cancel_left,add_sub_add_left_eq_sub,Int.mul_ediv_cancel_left _ hq'] using hB b

end KAM.II.Pure


