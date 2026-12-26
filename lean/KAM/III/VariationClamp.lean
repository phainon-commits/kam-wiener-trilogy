import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.Ring

/-! Variation of a smooth cutoff tested against a polynomial approximation.
Clipping the approximant permits the use of ordered sums, including grid samples. -/
noncomputable section
namespace KAM.III
open Set Finset
open scoped ENNReal

def clampLevel (T x : ℝ) : ℝ := max (-T) (min T x)

theorem clampLevel_mono (T : ℝ) : Monotone (clampLevel T) :=
  fun _ _ h => max_le_max le_rfl (min_le_min le_rfl h)

theorem abs_clampLevel {T : ℝ} (hT : 0 ≤ T) (x : ℝ) :
    |clampLevel T x| ≤ T := by
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem cutoff_clamp {w : ℝ → ℝ} {T E : ℝ} (hT : 0 ≤ T)
    {p e : ℝ} (he : |e| ≤ E) (hw : ∀ z, T-E ≤ |z| → w z = 0) :
    w (p+e) = w (clampLevel T p+e) := by
  rcases lt_trichotomy p (-T) with hp|hp|hp
  · have hc : clampLevel T p = -T := by
      unfold clampLevel
      rw [min_eq_right (by linarith),max_eq_left hp.le]
    rw [hc,hw (p+e),hw (-T+e)]
    · exact (by linarith [(abs_le.mp he).2] : T-E ≤ -(-T+e)).trans (neg_le_abs _)
    · exact (by linarith [(abs_le.mp he).2] : T-E ≤ -(p+e)).trans (neg_le_abs _)
  · rw [hp]
    simp [clampLevel,min_eq_right (by linarith : -T ≤ T)]
  · by_cases hp' : p ≤ T
    · simp [clampLevel,min_eq_right hp',max_eq_right hp.le]
    · have hc : clampLevel T p = T := by
        simp [clampLevel,min_eq_left (le_of_not_ge hp'),max_eq_right (by linarith : -T ≤ T)]
      rw [hc,hw (p+e),hw (T+e)]
      · exact (by linarith [(abs_le.mp he).1] : T-E ≤ T+e).trans (le_abs_self _)
      · exact (by linarith [(abs_le.mp he).1] : T-E ≤ p+e).trans (le_abs_self _)

private theorem clipped_sum {p : ℝ → ℝ} {a b T : ℝ}
    (hT : 0 ≤ T) (hp : MonotoneOn p (Icc a b) ∨ AntitoneOn p (Icc a b))
    {u : ℕ → ℝ} (hu : Monotone u) (hus : ∀ i, u i ∈ Icc a b) (n : ℕ) :
    ∑ i ∈ range n, |clampLevel T (p (u (i+1)))-clampLevel T (p (u i))| ≤ 2*T := by
  let g := fun i => clampLevel T (p (u i))
  have hg (i : ℕ) : |g i| ≤ T := abs_clampLevel hT _
  rcases hp with hp|hp
  · have hmono (i : ℕ) : g i ≤ g (i+1) := clampLevel_mono T
      (hp (hus i) (hus (i+1)) (hu (Nat.le_succ i)))
    change (∑ i ∈ range n, |g (i+1)-g i|) ≤ _
    simp_rw [abs_of_nonneg (sub_nonneg.mpr (hmono _))]
    rw [sum_range_sub g]
    linarith [(abs_le.mp (hg 0)).1,(abs_le.mp (hg n)).2]
  · have hanti (i : ℕ) : g (i+1) ≤ g i := clampLevel_mono T
      (hp (hus i) (hus (i+1)) (hu (Nat.le_succ i)))
    change (∑ i ∈ range n, |g (i+1)-g i|) ≤ _
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (hanti _)),neg_sub]
    have he : (∑ i ∈ range n, (g i-g (i+1))) = g 0-g n := by
      calc
        _ = -(∑ i ∈ range n, (g (i+1)-g i)) := by
          rw [← Finset.sum_neg_distrib]
          simp only [neg_sub]
        _ = _ := by rw [sum_range_sub g,neg_sub]
    rw [he]
    linarith [(abs_le.mp (hg n)).1,(abs_le.mp (hg 0)).2]

theorem cutoff_variation_monotone {a b T E Kx Kq Ke : ℝ} {p e : ℝ → ℝ}
    {w : ℝ → ℝ → ℝ} (hT : 0 ≤ T) (hKx : 0 ≤ Kx) (hKq : 0 ≤ Kq) (hKe : 0 ≤ Ke)
    (hp : MonotoneOn p (Icc a b) ∨ AntitoneOn p (Icc a b))
    (he : ∀ x ∈ Icc a b, |e x| ≤ E)
    (hE : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, |e x-e y| ≤ Ke*|x-y|)
    (hw : ∀ x ∈ Icc a b, ∀ z, T-E ≤ |z| → w x z = 0)
    (hW : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ v z, |v| ≤ T+E → |z| ≤ T+E →
      |w x v-w y z| ≤ Kx*|x-y|+Kq*|v-z|)
    {n : ℕ} {u : ℕ → ℝ} (hum : Monotone u) (hus : ∀ i, u i ∈ Icc a b) :
    (∑ i ∈ range n, |w (u (i+1)) (p (u (i+1))+e (u (i+1)))-w (u i) (p (u i)+e (u i))|) ≤
      2*Kq*T+(Kx+Kq*Ke)*(b-a) := by
  let g := fun x => clampLevel T (p x)
  let f := fun x => w x (g x+e x)
  have hf (i : ℕ) : w (u i) (p (u i)+e (u i)) = f (u i) :=
    cutoff_clamp hT (he _ (hus i)) (hw _ (hus i))
  simp_rw [hf]
  have hge (x : ℝ) (hx : x ∈ Icc a b) : |g x+e x| ≤ T+E :=
    (abs_add_le _ _).trans (add_le_add (abs_clampLevel hT _) (he x hx))
  have hstep (i : ℕ) :
      |f (u (i+1))-f (u i)| ≤
        (Kx+Kq*Ke)*(u (i+1)-u i)+Kq*|g (u (i+1))-g (u i)| := by
    have hh := hW _ (hus (i+1)) _ (hus i) _ _ (hge _ (hus (i+1))) (hge _ (hus i))
    have hinc : 0 ≤ u (i+1)-u i := sub_nonneg.mpr (hum (Nat.le_succ i))
    rw [abs_of_nonneg hinc] at hh
    have he' := hE _ (hus (i+1)) _ (hus i)
    rw [abs_of_nonneg hinc] at he'
    have hg' : |g (u (i+1))+e (u (i+1))-(g (u i)+e (u i))| ≤
        |g (u (i+1))-g (u i)| + Ke*(u (i+1)-u i) := by
      rw [show g (u (i+1))+e (u (i+1))-(g (u i)+e (u i)) =
        (g (u (i+1))-g (u i))+(e (u (i+1))-e (u i)) by ring]
      exact (abs_add_le _ _).trans (add_le_add_right he' _)
    exact hh.trans ((add_le_add_right (mul_le_mul_of_nonneg_left hg' hKq) _).trans_eq (by ring))

  refine (sum_le_sum (fun i _ => hstep i)).trans ?_
  rw [sum_add_distrib,← mul_sum,← mul_sum,sum_range_sub u]
  have hdist : u n-u 0 ≤ b-a := sub_le_sub (hus n).2 (hus 0).1
  have hsum := clipped_sum hT hp hum hus n
  exact (add_le_add (mul_le_mul_of_nonneg_left hdist (by positivity))
    (mul_le_mul_of_nonneg_left hsum hKq)).trans_eq (by ring)

end KAM.III


