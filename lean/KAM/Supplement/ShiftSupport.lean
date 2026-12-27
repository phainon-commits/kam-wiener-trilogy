import KAM.Supplement.ShiftMatch

/-! Exact observation support and the logarithmic positive-frequency count. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.II KAM.III KAM.III.Profile
open Wiener (X proj)
open Finset

theorem shift_val_zero {F : X} {k : ℤ} (hk : Jet.unpack r F k=0) : F.val k=0 := by
  change F.val k/(↑(Wiener.weight r k):ℂ)=0 at hk
  exact (div_eq_zero_iff.mp hk).resolve_right (Complex.ofReal_ne_zero.mpr (Wiener.weight_pos r k).ne')

theorem shift_band_of_proj {M : ℕ} {G : X} (hG : proj M G=G) : band M G := by
  intro k hk
  rw [← hG,Wiener.proj_apply,if_neg (not_le.mpr hk)]

theorem shift_band_mono {m n : ℕ} {G : X} (h : m ≤ n) (hG : band m G) : band n G :=
  fun k hk => hG k (h.trans_lt hk)

theorem shift_band_add {m : ℕ} {G H : X} (hG : band m G) (hH : band m H) : band m (G+H) := by
  intro k hk
  change G.val k+H.val k=0
  rw [hG k hk,hH k hk,add_zero]

theorem shift_early_and_sparse {ω L : ℝ} {P D d s M m : ℕ} (_hP : 0 < P) (hD : 0 < D)
    (hMp : M < P) (hMm : M ≤ m) (hDm : D*d ≤ m) (p : Phase) (hp : degree d p)
    {G H : X} (hG : proj M G=G) (hH : proj (D*d) H=H)
    (hHF : Jet.unpack r H=shiftedPhaseForce ω P D s L p)
    (hAvoid : ∀ k : ℤ, (P:ℤ) ∣ k → Jet.unpack r H k=0) :
    early P m (G+H) ∧ Sparse (M+d) (G+H) := by
  have hBandG := shift_band_of_proj hG
  have hBandH := shift_band_of_proj hH
  refine ⟨⟨shift_band_add (shift_band_mono hMm hBandG) (shift_band_mono hDm hBandH),?_⟩,?_⟩
  · intro k hk
    change G.val (k*(P:ℤ))+H.val (k*(P:ℤ))=0
    have ha : M<(k*(P:ℤ)).natAbs := by
      rw [Int.natAbs_mul,Int.natAbs_natCast]
      exact hMp.trans_le (by simpa using Nat.mul_le_mul_right P (Nat.one_le_iff_ne_zero.mpr (by simpa using hk)))
    rw [hBandG _ ha,shift_val_zero (hAvoid _ (dvd_mul_left _ _)),add_zero]
  · let A := (range M).image Nat.succ
    let B := (range d).image (fun j => (j+1)*D)
    have hA : A.card ≤ M := (card_image_le).trans_eq (card_range M)
    have hB : B.card ≤ d := (card_image_le).trans_eq (card_range d)
    refine ⟨A ∪ B, (card_union_le A B).trans (Nat.add_le_add hA hB),fun k hk hn => ?_⟩
    by_contra! hc
    rw [Finset.mem_union,not_or] at hc
    have hg : M < k := by
      by_contra! ht
      exact hc.1 (Finset.mem_image.mpr ⟨k-1,mem_range.mpr (by omega),by omega⟩)
    have hhG : G.val (k:ℤ)=0 := hBandG _ (by simpa)
    change G.val (k:ℤ)+H.val (k:ℤ)≠0 at hn
    rw [hhG,zero_add] at hn
    have hHk : Jet.unpack r H (k:ℤ) ≠ 0 := fun hz => hn (shift_val_zero hz)
    have hDiv : (D:ℤ) ∣ (k:ℤ) := by
      by_contra hd
      apply hHk
      rw [hHF,shiftedPhaseForce,if_neg hd]
    obtain ⟨j,hj⟩ := Int.natCast_dvd_natCast.mp hDiv
    have hj₀ : 0 < j := by
      by_contra! hh
      have he : j=0 := by omega
      simp [he] at hj
      omega
    have hjd : j ≤ d := by
      by_contra! hbad
      apply hHk
      rw [hj,Nat.cast_mul,mul_comm (D:ℤ),hHF,shiftedPhaseForce_row hD]
      simp only [shiftSource,hp (j:ℤ) (by simpa),mul_zero,zero_div]
    exact hc.2 (Finset.mem_image.mpr ⟨j-1,mem_range.mpr (by omega),by
      rw [Nat.sub_add_cancel (by omega : 1≤j),hj,Nat.mul_comm]⟩)

end KAM.Supplement
