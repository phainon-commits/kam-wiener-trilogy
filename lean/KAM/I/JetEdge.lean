import KAM.I.JetFinite
import Mathlib.Analysis.Complex.Basic

/-! Top Fourier rows and their common complex phases. -/
noncomputable section
namespace KAM.I.Jet
open Strip

/-- The retained top coefficient lies on a prescribed ray and carries a
lower bound. There is no condition on the signs of lower coefficients. -/
def Top (a : Seq) (m : ℤ) (Z : ℂ) (c : ℝ) : Prop :=
  (∀ i, m < i → a i = 0) ∧ ∃ r : ℝ, c ≤ r ∧ a m = Z * r

namespace Top
variable {a b : Seq} {m n : ℤ} {Z W : ℂ} {c d : ℝ}

theorem zero (m : ℤ) (Z : ℂ) : Top 0 m Z 0 :=
  ⟨fun _ _ => rfl,0,le_rfl,by simp⟩

theorem weaken (h : Top a m Z c) (hd : d ≤ c) : Top a m Z d := by
  obtain ⟨h,r,hr,e⟩ := h
  exact ⟨h,r,hd.trans hr,e⟩

theorem add (h : Top a m Z c) (g : Top b m Z d) : Top (a+b) m Z (c+d) := by
  obtain ⟨h,x,hx,ex⟩ := h
  obtain ⟨g,y,hy,ey⟩ := g
  exact ⟨fun i hi => by simp [h i hi,g i hi],x+y,add_le_add hx hy,by simp [ex,ey,mul_add]⟩

theorem scale (h : Top a m Z c) (W : ℂ) {d : ℝ} (hd : 0 ≤ d) :
    Top ((W*d) • a) m (W*Z) (d*c) := by
  obtain ⟨h,r,hr,e⟩ := h
  refine ⟨fun i hi => by simp [h i hi],d*r,mul_le_mul_of_nonneg_left hr hd,?_⟩
  rw [Pi.smul_apply,smul_eq_mul,e,Complex.ofReal_mul]
  ring

theorem spike (n : ℤ) (Z : ℂ) (x : ℝ) : Top (Strip.spike n (Z*x)) n Z x :=
  ⟨fun i hi => by simp [Strip.spike,hi.ne'],x,le_rfl,by simp [Strip.spike]⟩

theorem product (h : Top a m Z c) (g : Top b n W d) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    Top (conv a b) (m+n) (Z*W) (c*d) := by
  obtain ⟨h,x,hx,ex⟩ := h
  obtain ⟨g,y,hy,ey⟩ := g
  constructor
  · intro k hk
    have he : (fun i => a i*b (k-i)) = fun _ : ℤ => (0:ℂ) := by
      funext i
      by_cases hi : m < i
      · rw [h i hi,zero_mul]
      · rw [g _ (by omega),mul_zero]
    rw [conv,he,tsum_zero]
  · refine ⟨x*y,mul_le_mul hx hy hd (hc.trans hx),?_⟩
    unfold conv
    rw [tsum_eq_single m]
    · rw [add_sub_cancel_left,ex,ey,Complex.ofReal_mul]
      ring
    · intro i hi
      by_cases him : m < i
      · rw [h i him,zero_mul]
      · rw [g _ (by omega),mul_zero]

theorem sum {ι : Type*} (s : Finset ι) (a : ι → Seq) (c : ι → ℝ)
    (h : ∀ i ∈ s, Top (a i) m Z (c i)) :
    Top (∑ i ∈ s, a i) m Z (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using zero m Z
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

end Top
end KAM.I.Jet
