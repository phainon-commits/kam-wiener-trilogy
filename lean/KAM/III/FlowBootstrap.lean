import KAM.III.FlowCompare

/-! A finite continuation argument along the segment that adds the entire high force. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : SparsePairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}


theorem continue_bound {Q : ℝ → ℝ → Prop} {b d v : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (he : Q 0 0)
    (hex : ∀ y ∈ Set.Icc (0:ℝ) 1, ∃ a, Q y a)
    (hstep : ∀ y z a c, 0 ≤ y → y ≤ z → z ≤ 1 → Q y a → Q z c →
      c ≤ d*(z-y)+a ∧ (a ≤ 2*b → c ≤ 2*b → c ≤ b*(z-y)+a)) (hv : Q 1 v) :
    v ≤ b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (d/b)
  have hn' := lt_of_le_of_lt (div_nonneg hd hb.le) hn
  have hi : d*(n:ℝ)⁻¹ ≤ b := by
    rw [← div_eq_mul_inv,div_le_iff₀ hn',mul_comm]
    exact ((div_lt_iff₀ hb).mp hn).le
  have h (k : ℕ) (hk : k ≤ n) : ∃ a, Q (k/n) a ∧ a ≤ b*(k/n) := by
    induction k with
    | zero => exact ⟨0,by simpa using he,by simp⟩
    | succ k ih =>
      obtain ⟨a,ha,ha'⟩ := ih (by omega)
      have h₁ : (0:ℝ) ≤ (k:ℝ)/n := by positivity
      have h₂ : (k:ℝ)/n ≤ ((k+1:ℕ):ℝ)/n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn'.le
      have h₃ : ((k+1:ℕ):ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
      obtain ⟨c,hc⟩ := hex _ ⟨h₁.trans h₂,h₃⟩
      obtain ⟨ho,hf⟩ := hstep _ _ _ _ h₁ h₂ h₃ ha hc
      have heq : ((k+1:ℕ):ℝ)/n-(k:ℝ)/n = (n:ℝ)⁻¹ := by push_cast; ring
      rw [heq] at ho
      have ha₁ := ha'.trans (mul_le_of_le_one_right hb.le (h₂.trans h₃))
      have hf' := hf (by linarith) (by linarith)
      exact ⟨c,hc,by linarith only [hf',ha']⟩
  obtain ⟨a,ha,ha'⟩ := h n le_rfl
  rw [div_self hn'.ne'] at ha ha'
  have ht := (hstep 1 1 a v zero_le_one le_rfl le_rfl ha hv).1
  linarith

def partialInput (K : ℕ) (f : X) (y : ℝ) := proj K f + y • (f-proj K f)

@[simp] theorem part_zero (K : ℕ) (f : X) : partialInput K f 0 = proj K f := by
  simp [partialInput]
@[simp] theorem part_one (K : ℕ) (f : X) : partialInput K f 1 = f := by
  simp [partialInput]

theorem part_low (K : ℕ) (f : X) (y : ℝ) : proj K (partialInput K f y) = proj K f := by
  rw [partialInput,map_add,map_smul,map_sub,Wiener.proj_idem,sub_self,smul_zero,add_zero]

theorem part_high (h : K ≤ L) (hf : proj L f = f) (y : ℝ) :
    proj L (partialInput K f y) = partialInput K f y := by
  rw [partialInput,map_add,map_smul,proj_embed h,band_support h hf]

theorem part_norm (K : ℕ) (f : X) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    ‖partialInput K f y‖ ≤ ‖f‖ := by
  refine (norm_add_le ..).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hy.1]
  exact (add_le_add_right (mul_le_of_le_one_left (norm_nonneg _) hy.2) _).trans_eq
    (Wiener.proj_sum _ _)

theorem part_step (K : ℕ) {p : ℝ} (hp : 0 < p) (hf : ‖f‖ ≤ t) {y z : ℝ} (hy : y ≤ z) :
    unitStep (High.H p) (partialInput K f z) (partialInput K f y) ≤
      High.gamma p t * (z-y) := by
  have hH : 0 < High.H p := Real.rpow_pos_of_pos hp _
  rw [unitStep,partialInput,partialInput,add_sub_add_left_eq_sub,← sub_smul,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hy)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ((high_norm K f).trans hf)
    (sub_nonneg.mpr hy)) (by positivity)).trans_eq (by unfold High.gamma; ring)

end KAM.III.Flow
