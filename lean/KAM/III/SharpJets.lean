import KAM.III.SharpType

/-! Width for the second and third carrier jets in an entire record interval. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem wide_record (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hL : L ≤ h.Q j) {d : ℕ} {e : ℝ} (hd : d ≤ 4)
    (hb : ∀ S : ℝ, Bands.Budget (h.P j) S d e) :
    Mem (wide L) (Slow.jet d (axis ω r 0 f)) ∧
      size (wide L) (Slow.jet d (axis ω r 0 f)) ≤ Bands.D d*(h.P j:ℝ)^e := by
  have ha (i : ℕ) (hi : 0 < i) (hi' : i ≤ L) :=
    Bands.all_prefix h j (Nat.cast_pos.mpr hi) (Nat.cast_le.mpr (hi'.trans hL)) (hb _)
  have hh := wide_prefix h.data reg le_rfl hf hd (by norm_num [r] : 0 ≤ r) ha
  rw [he,← mul_assoc (512^d * Slow.cost r)] at hh
  exact ⟨hh.1,hh.2.trans (mul_le_of_le_one_right (mul_nonneg (Bands.D_pos d).le
    (Real.rpow_nonneg (Nat.cast_nonneg _) _)) ht)⟩

theorem jet_three (v : Strip.Seq) : Slow.jet 3 v = second (D v) := rfl

theorem jet_two (v : Strip.Seq) : Slow.jet 2 v = D (D v) := rfl

theorem wide_third (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f) (hL : L ≤ h.Q j) :
    Mem (wide L) (second (D (axis ω r 0 f))) ∧
      size (wide L) (second (D (axis ω r 0 f))) ≤ Bands.D 3*(h.P j:ℝ)^(1.43:ℝ) := by
  rw [← jet_three]
  exact wide_record (e := 1.43) h reg hf ht he hL (by decide : 3 ≤ 4)
    (fun _ => by rw [show ((3:ℕ):ℝ) = 3 by norm_num]; exact Bands.third_budget)

theorem wide_second (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f) (hL : L ≤ h.Q j) :
    Mem (wide L) (D (D (axis ω r 0 f))) ∧
      size (wide L) (D (D (axis ω r 0 f))) ≤ Bands.D 2*(h.P j:ℝ)^(0.495:ℝ) := by
  rw [← jet_two]
  exact wide_record (e := 0.495) h reg hf ht he hL (by decide : 2 ≤ 4)
    (fun _ => by rw [show ((2:ℕ):ℝ) = 2 by norm_num]; exact Bands.curvature_budget)

end KAM.III.Sharp
