import KAM.III.SharpLabelRatio

/-! Arithmetic label and normalized estimate for every retained row. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

structure Label (ω : ℝ) (P Q L : ℕ) (δ : ℝ) (F : Strip.Seq) (i : ℤ)
    (a : ℕ) (l : ℤ) : Prop where
  band : InBand L δ i
  pos : 0 < a
  eq : i = (a:ℤ)*(Q:ℤ)+l*(P:ℤ)
  near : |(i:ℝ)-(a:ℝ)*Q| ≤ δ*Q
  bill : ticket ω L F i ≤ (Q:ℝ)^(2-r)*(1+2000*δ)*
    ((a:ℝ)^(-r)*higherWeight a l*‖F i‖)

theorem label_exists (h : SparsePairs hw) (j : ℕ) {δ : ℝ} (F : Strip.Seq)
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hQ : h.Q j ≤ 8*L) (hl : (L:ℝ) ≤ (h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ))
    (i : ℤ) (hi : InBand L δ i) (hd : h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ)) :
    ∃ a l, Label ω (h.P j) (h.Q j) L δ F i a l := by
  let v := CF.pair hw (h.index j+1)
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have ht : 0 < L := by omega
  have hr := scale_room h j hs
  obtain ⟨⟨a,l⟩,⟨ha,hn⟩,_⟩ := cluster_labels v i (round ((i:ℝ)*ω))
  have h₁ : (h.Q j:ℝ)/10 ≤ (i:ℝ) := by
    have hx : (h.Q j:ℝ) ≤ 8*L := by exact_mod_cast hQ
    linarith only [hx,hi.bounds.1,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
      Nat.cast_nonneg (α:=ℝ) L]
  have h₂ : (i:ℝ) ≤ 2*(h.Q j:ℝ)*(h.P j:ℝ)^(0.04:ℝ) := by
    have hu := hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hp) (by norm_num : (0.01:ℝ) ≤ 0.04)) (by positivity))
    linarith only [hu,hi.bounds.2,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
      Nat.cast_nonneg (α:=ℝ) L]
  have hv := hr.linear_error ha hn hd
  obtain ⟨ha₀,ha',_,hb⟩ := hr.label_size ha h₁ h₂ hv
  lift a to ℕ using ha₀.le
  have ha₁ : 0 < a := by change 0 < (a:ℤ) at ha₀; omega
  rw [Int.cast_natCast] at ha' hb
  have h₃ := hr.inverse ha₁ ha' ha hn hd
  exact ⟨a,l,hi,ha₁,ha,hb.trans (mul_le_mul_of_nonneg_right hδ (by positivity)),
    cluster_ticket ht hq ha₁ (hr.pos.trans_le hδ) he hQ hr.pos hδ hi hb h₃ F⟩

end KAM.III.Sharp
