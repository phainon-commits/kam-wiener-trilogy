import KAM.II.CentralNeighbors
import KAM.II.PhaseProjection

/-! If a column beats the linear tail, one row has simultaneously
large normalized weight and large Fourier amplitude. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

def centralFactor (r s : ℝ) := 2 + bandMass r s

theorem centralFactor_ge (r s : ℝ) : 1 ≤ centralFactor r s := by
  unfold centralFactor
  linarith [bandMass_pos r s]

theorem centralFactor_pos (r s : ℝ) : 0 < centralFactor r s :=
  zero_lt_one.trans_le (centralFactor_ge r s)

theorem find_row {S : Finset ℕ} {w p : ℕ → ℝ} {D : ℝ} (hD : 0 < D)
    (hw : ∀ i ∈ S, 0 ≤ w i) (hp : ∀ i ∈ S, 0 ≤ p i)
    (hs : (∑ i ∈ S, w i) ≤ D-2) (he : (∑ i ∈ S, (p i)^2) ≤ 1)
    (hg : 1 < ∑ i ∈ S, w i*p i) :
    ∃ a ∈ S, 1 ≤ D^2*w a ∧ 1 ≤ D*p a := by
  by_contra! hc
  have hh (i) (hi : i ∈ S) : D*(w i*p i) ≤ w i+(p i)^2 := by
    rcases le_total (D*p i) 1 with h|h
    · rw [mul_left_comm]
      exact (mul_le_of_le_one_right (hw i hi) h).trans (le_add_of_nonneg_right (sq_nonneg _))
    have h₁ : D^2*w i < 1 := lt_of_not_ge (fun hh => (hc i hi hh).not_ge h)
    have h₂ : D*w i ≤ p i := by apply le_of_mul_le_mul_left _ hD; nlinarith
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right h₂ (hp i hi)).trans
      (by rw [sq]; exact le_add_of_nonneg_left (hw i hi))
  have hu := Finset.sum_le_sum hh
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at hu
  linarith only [hu,hs,he,mul_lt_mul_of_pos_left hg hD]

def Localized (L : ℕ) (U : ℝ) (f : Strip.Seq) : Prop :=
  ∀ i ∈ centralBand L, |(i:ℝ)-L| * ‖f i‖ ≤ U*L

variable {ω τ γ r s U : ℝ} {N L a : ℕ} {w : Window ω N} {f g : Strip.Seq}

structure Anchor (ω r s : ℝ) (N L a : ℕ) (f : Strip.Seq) : Prop where
  mem : a ∈ centralBand L
  weight : 1 ≤ (centralFactor r s)^2*centralWeight ω r s N L a
  amp : 1 ≤ centralFactor r s * ‖f a‖

theorem Window.Far.anchor (hl : w.Far (r-s) L) (h : Assumptions ω τ γ r s)
    (hf : Phase f) (hg : 1 < centralValue ω r s N L f) :
    ∃ a, Anchor ω r s N L a f := by
  have hs : (∑ i ∈ centralBand L, centralWeight ω r s N L i) ≤ centralFactor r s-2 := by
    simpa only [centralFactor,add_sub_cancel_left] using hl.total h
  obtain ⟨a,ha,hw,hp⟩ := find_row (centralFactor_pos r s)
    (fun i _ => weight_nonneg h N L i) (fun i _ => norm_nonneg (f i)) hs
    (hf.energy (centralBand L)) hg
  exact ⟨a,ha,hw,hp⟩

theorem Anchor.center (ha : Anchor ω r s N L a f) (hf : Localized L U f) :
    |(a:ℝ)-L| ≤ centralFactor r s * (U*L) := by
  have hh := mul_le_mul_of_nonneg_left (hf a ha.mem) (centralFactor_pos r s).le
  linarith only [hh,mul_le_mul_of_nonneg_left ha.amp (abs_nonneg ((a:ℝ)-L))]

theorem Anchor.single (ha : Anchor ω r s N L a f) (hl : w.Far (r-s) L)
    (h : Assumptions ω τ γ r s) (hf : Localized L U f) :
    centralWeight ω r s N L a ≤ 1+2^⌈r⌉₊*(centralFactor r s*U) := by
  apply (weight_carrier h hl.high ha.mem).trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [div_le_iff₀ hl.pos,mul_assoc]
  exact ha.center hf

end KAM.II
