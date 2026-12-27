import KAM.Supplement.JetEdge
import KAM.II.ColumnPath
import Mathlib.Algebra.Order.Ring.Star

/-! Actual one-pair paths with positive-width Fourier norm bounds. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetStep (G : X) (n : ℕ) : X := proj (n+1) G - proj n G

def jetPrefix (G : X) (n : ℕ) (a : ℝ) : X := proj n G + a • jetStep G n

@[simp] theorem jetPrefix_zero (G : X) (n : ℕ) : jetPrefix G n 0 = proj n G := by
  simp [jetPrefix]

@[simp] theorem jetPrefix_one (G : X) (n : ℕ) : jetPrefix G n 1 = proj (n+1) G := by
  simp [jetPrefix,jetStep]

theorem jetStep_proj (G : X) (n : ℕ) : proj (n+1) (jetStep G n) = jetStep G n := by
  rw [jetStep,map_sub,proj_embed le_rfl,proj_embed (Nat.le_succ _)]

theorem jetPrefix_proj (G : X) (n : ℕ) (a : ℝ) :
    proj (n+1) (jetPrefix G n a) = jetPrefix G n a := by
  rw [jetPrefix,map_add,map_smul,proj_embed (Nat.le_succ _),jetStep_proj]

theorem jetPrefix_norm (G : X) (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0:ℝ) 1) :
    ‖jetPrefix G n a‖ ≤ ‖G‖ := by
  have he : jetPrefix G n a = (1-a) • proj n G + a • proj (n+1) G := by
    rw [jetPrefix,jetStep,smul_sub,sub_smul,one_smul]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr ha.2),
    Real.norm_of_nonneg ha.1]
  exact (add_le_add (mul_le_mul_of_nonneg_left (Wiener.proj_norm n G) (sub_nonneg.mpr ha.2))
    (mul_le_mul_of_nonneg_left (Wiener.proj_norm (n+1) G) ha.1)).trans_eq (by ring)

theorem jet_forward_strip {u v : ℝ → Seq} {B t ρ : ℝ} (ht : 0 ≤ t)
    (h : ∀ z ∈ Set.Icc 0 t, ∀ i, HasDerivAt (fun y => u y i) (v z i) z)
    (hh : ∀ z ∈ Set.Icc 0 t, Mem ρ (v z) ∧ size ρ (v z) ≤ B) :
    Mem ρ (u t - u 0) ∧ size ρ (u t - u 0) ≤ B * t := by
  have hb (s : Finset ℤ) : ∑ i ∈ s, weight ρ i * ‖(u t - u 0) i‖ ≤ B * t := by
    let c := fun i => (weight ρ i : ℂ) * Shell.phaseTest ((u t-u 0) i)
    let F := fun z => ∑ i ∈ s, c i * u z i
    let D' := fun z => ∑ i ∈ s, c i * v z i
    have hd (z) (hz : z ∈ Set.Icc 0 t) : HasDerivAt F (D' z) z :=
      HasDerivAt.fun_sum fun i _ => (h z hz i).const_mul (c i)
    have hn (z) (hz : z ∈ Set.Icc 0 t) : ‖D' z‖ ≤ B := by
      obtain ⟨hm,hb⟩ := hh z hz
      have ht : Summable (fun k => weight ρ k * ‖v z k‖) := hm
      refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans
        ((ht.sum_le_tsum s (fun i _ => mul_nonneg (weight_pos ρ i).le
          (norm_nonneg _))).trans hb))
      intro i _
      rw [norm_mul]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      dsimp only [c]
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (weight_pos ρ i)]
      exact mul_le_of_le_one_right (weight_pos _ _).le (Shell.phaseTest_le _)
    have hx := (convex_Icc (0:ℝ) t).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd z hz).hasDerivWithinAt) hn
      (x := (0:ℝ)) ⟨le_rfl,ht⟩ (y := t) ⟨ht,le_rfl⟩
    have he : F t - F 0 = ((∑ i ∈ s, weight ρ i * ‖(u t-u 0) i‖ : ℝ):ℂ) := by
      rw [Complex.ofReal_sum]
      unfold F
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← mul_sub,Complex.ofReal_mul]
      dsimp only [c]
      rw [mul_assoc,← Pi.sub_apply,Shell.phaseTest_mul]
    rw [he,Complex.norm_real,Real.norm_eq_abs,sub_zero,Real.norm_eq_abs,abs_of_nonneg ht] at hx
    exact (le_abs_self _).trans hx
  have hs := summable_of_sum_le
    (fun i => mul_nonneg (weight_pos ρ i).le (norm_nonneg _)) hb
  exact ⟨hs,hs.tsum_le_of_sum_le hb⟩

theorem jetPrefix_column_row {ω τ γ C r : ℝ} (reg : Shell.Regime ω τ γ C r)
    (hw : Irrational ω) {G : X} (hG : ‖G‖ ≤ Shell.small τ C r)
    (n : ℕ) {a : ℝ} (ha : a ∈ Set.Icc 0 1) (i : ℤ) :
    HasDerivAt (fun y => axis ω r 0 (jetPrefix G n y) i)
      (Jet.unpack 0 (column ω r 0 (jetPrefix G n a) (jetStep G n)) i) a := by
  have h := Recovery.shift_deriv (column_derivative reg hw le_rfl (Nat.succ_pos n)
    ((jetPrefix_norm G n ha).trans hG) (jetPrefix_proj G n a) (jetStep_proj G n))
  exact (readRow 0 i).hasFDerivAt.comp_hasDerivAt a h

theorem jet_prefix_telescoping {u : ℕ → ℝ → Seq} {c : ℝ} {b : ℕ → ℝ} {N : ℕ}
    (hc : 0 ≤ c) (h0 : u 0 0 = 0)
    (hjoin : ∀ n : ℕ, u (n+1) 0 = u n 1)
    (hstep : ∀ (n : ℕ) (a : ℝ), n < N → a ∈ Set.Icc (0:ℝ) 1 →
      Mem (c/((n+1:ℕ):ℝ)) (u n a-u n 0) ∧ size (c/((n+1:ℕ):ℝ)) (u n a-u n 0) ≤ b n) :
    ∀ (n : ℕ) (a : ℝ), n < N → a ∈ Set.Icc (0:ℝ) 1 →
      Mem (c/((n+1:ℕ):ℝ)) (u n a) ∧
        size (c/((n+1:ℕ):ℝ)) (u n a) ≤ ∑ m ∈ Finset.range (n+1), b m := by
  intro n
  induction n with
  | zero =>
    intro a hn ha
    simpa [h0] using hstep 0 a hn ha
  | succ n ih =>
    intro a hN ha
    have hn := ih 1 (by omega) ⟨by norm_num,le_rfl⟩
    have hR : c/((n+1+1:ℕ):ℝ) ≤ c/((n+1:ℕ):ℝ) :=
      div_le_div_of_nonneg_left hc (by positivity) (by norm_num [Nat.cast_add])
    have hn' := hn.1.restrict hR
    have hs := hstep (n+1) a hN ha
    rw [hjoin] at hs
    have ht := hs.1.add hn'.1
    rw [sub_add_cancel] at ht
    rw [Finset.sum_range_succ]
    exact ⟨ht.1,ht.2.trans (by linarith [hs.2,hn'.2.trans hn.2])⟩

end KAM.Supplement
