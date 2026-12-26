import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Linarith

/-! A transport comparison on the real circle. The test line at the
maximum moves with the velocity at that point. -/
noncomputable section
namespace KAM.III
open Set Filter
open scoped Topology

private theorem deriv_nonneg_at_left_max {g : ℝ → ℝ} {t d : ℝ}
    (hd : HasDerivAt g d t) (h : ∀ᶠ s in 𝓝[<] t, g s ≤ g t) : 0 ≤ d := by
  have ht := (hasDerivWithinAt_iff_tendsto_slope.mp
    (hd.hasDerivWithinAt (s := Iio t)))
  rw [show Iio t \ {t} = Iio t by ext x; simp] at ht
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin, h] with s hs hgs
  rw [slope_def_field]
  exact div_nonneg_of_nonpos (sub_nonpos.mpr hgs)
    (sub_nonpos.mpr (show s ≤ t from hs.le))

theorem transport_upper {Z : ℝ → ℝ → ℝ} {V : ℝ → ℝ → ℝ} {B D : ℝ}
    (hcont : ContinuousOn (fun tx : ℝ × ℝ => Z tx.1 tx.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (hperiod : ∀ t, Function.Periodic (Z t) 1)
    (hzero : ∀ x, Z 0 x ≤ D)
    (hline : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ∃ d ≤ B,
      HasDerivAt (fun s => Z s (x + V t x * (s-t))) d t) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x, Z t x ≤ D+B*t := by
  intro t ht x
  by_contra! h
  let ε := (Z t x-(D+B*t))/2
  have hε : 0 < ε := by dsimp [ε]; linarith
  let G := fun tx : ℝ × ℝ => Z tx.1 tx.2 - (B+ε)*tx.1
  let K := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK' : K.Nonempty := ⟨(0,0),⟨by simp,by simp⟩⟩
  have hg : ContinuousOn G K := hcont.sub (continuous_const.mul continuous_fst).continuousOn
  obtain ⟨tx,htx,hmax⟩ := hK.exists_isMaxOn hK' hg
  obtain ⟨τ,y⟩ := tx
  have hz (s z : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : G (s,z) ≤ G (τ,y) := by
    have hz' : (s,Int.fract z) ∈ K :=
      ⟨hs,Int.fract_nonneg z,(Int.fract_lt_one z).le⟩
    have he : Z s (Int.fract z) = Z s z := by
      simpa only [Int.fract,mul_one] using (hperiod s).sub_int_mul_eq (x := z) ⌊z⌋
    have hmax' : G (s,Int.fract z) ≤ G (τ,y) := hmax hz'
    simpa only [G,he] using hmax'
  have hmaxD : D < G (τ,y) := by
    have hG : D < G (t,x) := by
      change D < Z t x - (B+ε)*t
      have hh := mul_le_mul_of_nonneg_left ht.2 hε.le
      have he : 2*ε = Z t x-(D+B*t) := by dsimp [ε]; ring
      nlinarith
    exact hG.trans_le (hz t x ht)
  have hτ0 : 0 < τ := by
    rcases htx.1.1.eq_or_lt with he|he
    · change 0 = τ at he
      subst τ
      exact False.elim (hmaxD.not_ge (by simpa [G] using hzero y))
    exact he
  obtain ⟨d,hd,hd'⟩ := hline τ ⟨hτ0,htx.1.2⟩ y
  have hm : ∀ᶠ s in 𝓝[<] τ,
      Z s (y+V τ y*(s-τ))-(B+ε)*s ≤ Z τ (y+V τ y*(τ-τ))-(B+ε)*τ := by
    have h0 : Ioi (0:ℝ) ∈ 𝓝[<] τ := nhdsWithin_le_nhds (Ioi_mem_nhds hτ0)
    filter_upwards [self_mem_nhdsWithin,h0] with s hs hs'
    have hYs := hz s (y+V τ y*(s-τ)) ⟨hs'.le,hs.le.trans htx.1.2⟩
    simpa [G] using hYs
  have hd'' := hd'.sub ((hasDerivAt_id τ).const_mul (B+ε))
  linarith [deriv_nonneg_at_left_max hd'' hm]

theorem transport_abs {Z : ℝ → ℝ → ℝ} {V : ℝ → ℝ → ℝ} {B D : ℝ}
    (hcont : ContinuousOn (fun tx : ℝ × ℝ => Z tx.1 tx.2) (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (hperiod : ∀ t, Function.Periodic (Z t) 1)
    (hzero : ∀ x, |Z 0 x| ≤ D)
    (hline : ∀ t ∈ Ioc (0:ℝ) 1, ∀ x, ∃ d, |d| ≤ B ∧
      HasDerivAt (fun s => Z s (x + V t x * (s-t))) d t) :
    ∀ t ∈ Icc (0:ℝ) 1, ∀ x, |Z t x| ≤ D+B*t := by
  have hu := transport_upper (V := V) hcont hperiod
    (fun x => (le_abs_self _).trans (hzero x)) (B := B)
    (by
      intro t ht x
      obtain ⟨d,hd,hder⟩ := hline t ht x
      exact ⟨d,(le_abs_self _).trans hd,hder⟩)
  have hl := transport_upper (Z := fun t x => -Z t x) (V := V) hcont.neg
    (fun t x => congrArg Neg.neg (hperiod t x))
    (fun x => (neg_le_abs _).trans (hzero x)) (B := B)
    (by
      intro t ht x
      obtain ⟨d,hd,hder⟩ := hline t ht x
      exact ⟨-d,(neg_le_abs _).trans hd,hder.neg⟩)
  intro t ht x
  exact abs_le.mpr ⟨by linarith [hl t ht x],hu t ht x⟩


theorem transport_abs_coupled {ι : Type*} [Nonempty ι]
    {Z V : ι → ℝ → ℝ → ℝ} {D B K target coarse : ℝ}
    (hK0 : 0 ≤ K) (hK1 : K < 1) (hB : 0 ≤ B)
    (hcont : ∀ i, ContinuousOn (fun tx : ℝ × ℝ => Z i tx.1 tx.2)
      (Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1))
    (hperiod : ∀ i t, Function.Periodic (Z i t) 1)
    (hzero : ∀ i x, |Z i 0 x| ≤ D)
    (hcoarse : ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ x, |Z i t x| ≤ coarse)
    (hline : ∀ A, (∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ x, |Z i t x| ≤ A) →
      ∀ i t, t ∈ Ioc (0:ℝ) 1 → ∀ x, ∃ d, |d| ≤ B+K*A ∧
        HasDerivAt (fun s => Z i s (x+V i t x*(s-t))) d t)
    (htarget : D+B ≤ (1-K)*target) :
    ∀ i t, t ∈ Icc (0:ℝ) 1 → ∀ x, |Z i t x| ≤ target := by
  let s : Set ℝ := {z | ∃ (i : ι) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ ∃ x, z = |Z i t x|}
  have hs : s.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨|Z i 0 0|,i,0,by simp,0,rfl⟩
  have hb : BddAbove s := by
    refine ⟨coarse,?_⟩
    rintro _ ⟨i,t,ht,x,rfl⟩
    exact hcoarse i t ht x
  let A := sSup s
  have hA (i : ι) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) (x : ℝ) : |Z i t x| ≤ A :=
    le_csSup hb ⟨i,t,ht,x,rfl⟩
  have hA0 : 0 ≤ A := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (abs_nonneg _).trans (hA i 0 (by simp) 0)
  have hC : 0 ≤ B+K*A := add_nonneg hB (mul_nonneg hK0 hA0)
  have hA' : A ≤ D+(B+K*A) := by
    apply csSup_le hs
    rintro _ ⟨i,t,ht,x,rfl⟩
    have hh := transport_abs (hcont i) (hperiod i) (hzero i) (hline A hA i) t ht x
    exact hh.trans (by linarith [mul_le_of_le_one_right hC ht.2])
  have hle : (1-K)*A ≤ (1-K)*target := (by linarith : (1-K)*A ≤ D+B).trans htarget
  have hfinal := (mul_le_mul_iff_right₀ (sub_pos.mpr hK1)).1 hle
  exact fun i t ht x => (hA i t ht x).trans hfinal

end KAM.III

