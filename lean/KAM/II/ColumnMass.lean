import KAM.II.ColumnRows

/-! The two central bands are disjoint. Absolute values on their union
have no phase loss beyond the two off-band tails. -/
noncomputable section
namespace KAM.II
open KAM.I
open KAM.I.Strip KAM.I.Newton
open Wiener (X proj)

variable {ω τ γ C r s : ℝ} {f H : X} {L : ℕ}

variable {ρ J σ M : ℝ} {u v b g : Strip.Seq}


open scoped ComplexConjugate
variable {z : ℂ}

theorem split_pair (r : ℝ) (hL : 0 < L) (hz : ‖z‖ = 1) (hr : 0 ≤ ρ)
    (hu : Mem ρ u) (hreal : RealSeq u) (i : ℤ) :
    let F := carrier (L:ℤ) u
    let c := (L:ℝ)^(-r)/2
    ‖compose (Jet.unpack r (cosine L z hz)) u i‖ =
      c * ‖z * F i + conj z * conj (F (-i))‖ := by
  let G := Jet.unpack r (cosine L z hz)
  have hG : Jet.Supported {(L:ℤ),-(L:ℤ)} G := by
    intro i hi
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hi
    simp [G,cosine_unpack r hL,hi.1,hi.2]
  have hne : (L:ℤ) ≠ -(L:ℤ) := by omega
  dsimp only
  rw [Jet.compose_sum hG,Finset.sum_insert (by simpa using hne),Finset.sum_singleton,carrier_terms,
    carrier_terms,carrier_reflect hr hu hreal,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,
    smul_eq_mul,smul_eq_mul]
  unfold G
  rw [cosine_unpack r hL,cosine_unpack r hL,if_pos rfl,if_neg hne.symm,if_pos rfl]
  rw [show reflect (carrier (L:ℤ) u) i = conj (carrier (L:ℤ) u (-i)) from rfl]
  let c := (L:ℝ)^(-r)/2
  rw [show ((↑((L:ℝ)^(-r)):ℂ)*z/2)*carrier (L:ℤ) u i +
      ((↑((L:ℝ)^(-r)):ℂ)*conj z/2)*conj (carrier (L:ℤ) u (-i)) =
      (c:ℂ)*(z * carrier (L:ℤ) u i + conj z * conj (carrier (L:ℤ) u (-i))) by
        unfold c; push_cast; ring,
    norm_mul,Complex.norm_real,Real.norm_of_nonneg (show 0 ≤ c by unfold c; positivity)]

theorem disjoint_pair {X Y : ℂ} {A B : ℝ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hp : P → ¬ Q) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hX : ¬ P → ‖X‖ ≤ 2*A) (hY : ¬ Q → ‖Y‖ ≤ 2*B) :
    |‖X+Y‖ - ((if P then ‖X‖ else 0) + (if Q then ‖Y‖ else 0))| ≤ 2*(A+B) := by
  by_cases h : P
  · rw [if_pos h,if_neg (hp h),add_zero]
    have hs := abs_norm_sub_norm_le (X+Y) X
    rw [add_sub_cancel_left] at hs
    linarith [hY (hp h)]
  rw [if_neg h,zero_add]
  by_cases h' : Q
  · rw [if_pos h']
    have hs := abs_norm_sub_norm_le (X+Y) Y
    rw [add_sub_cancel_right] at hs
    linarith [hX h]
  rw [if_neg h',sub_zero,abs_of_nonneg (norm_nonneg _)]
  linarith [hX h,hY h',norm_add_le X Y]

def rowMass (s : ℝ) (v : Strip.Seq) (i : ℤ) := Wiener.weight s i * ‖v i‖

theorem split_error (ω r s : ℝ) (hL : 0 < L) (hz : ‖z‖ = 1) (hr : 0 < ρ)
    (hu : Mem ρ u) (hd : Mem ρ (D u)) (hreal : RealSeq u) (i : ℤ) :
    let F := carrier (L:ℤ) u
    let M := rowMass s (flat ω (conv (D u) F))
    let G := compose (Jet.unpack r (cosine L z hz)) u
    |rowMass s (flat ω G) i - ((L:ℝ)^(-r)/2)*(portion ω s L F i + portion ω s L F (-i))| ≤
      (L:ℝ)^(-r) * (M i + M (-i)) := by
  let F := carrier (L:ℤ) u
  let V := conv (D u) F
  have hq (h : i ∈ centralRows L) : -i ∉ centralRows L := by
    intro k
    rw [central_mem hL] at h k
    rw [Int.cast_neg] at k
    linarith [(abs_le.mp h).1,(abs_le.mp k).1,show (0:ℝ) < L by positivity]
  have hf := disjoint_pair (X := z*F i) (Y := conj z * conj (F (-i))) hq
    (norm_nonneg (V i)) (norm_nonneg (V (-i)))
    (fun hi => by rw [norm_mul,hz,one_mul]; exact off_band_row hL hr hu hd hi)
    (fun hi => by simp only [norm_mul,Complex.norm_conj,hz,one_mul]; exact off_band_row hL hr hu hd hi)
  simp only [norm_mul,Complex.norm_conj,hz,one_mul] at hf
  dsimp only
  simp only [rowMass,portion,flat_norm,split_pair r hL hz hr.le hu hreal,
    Wiener.weight_neg,chord_neg]
  let D' := Wiener.weight s i * ((chord ω i)⁻¹)^2 * ((L:ℝ)^(-r)/2)
  have hw := Wiener.weight_pos s i
  have hh := mul_le_mul_of_nonneg_left hf (show 0 ≤ D' by unfold D'; positivity)
  rw [← abs_of_nonneg (show 0 ≤ D' by unfold D'; positivity),← abs_mul] at hh
  rw [abs_of_nonneg (show 0 ≤ D' by unfold D'; positivity)] at hh
  unfold D' V F at hh
  split_ifs at hh ⊢ <;> convert hh using 1 <;> first | rfl | (apply congrArg abs; ring) | ring

end KAM.II
