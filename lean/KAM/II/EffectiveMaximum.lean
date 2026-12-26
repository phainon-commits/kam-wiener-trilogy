import KAM.II.EffectivePairs

/-! An unscaled maximum of opposite-pair half distances, with the linear baseline. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Recovery
open Wiener (X proj)
variable {N D m W : ℕ} {t R U δ : ℝ} {F G : X → X}

def value (F : X → X) (t : ℝ) (u : Grid N D m W) : ℝ :=
  if ‖u.low t‖ ≤ t ∧ N < u.2.1.val then sample F t (u.low t) u.high else 0

def maximum (N D m W : ℕ) (F : X → X) (t R : ℝ) :=
  max (t*R) (Finset.univ.sup' Finset.univ_nonempty (value (N:=N) (D:=D) (m:=m) (W:=W) F t))

theorem base_le (N D m W : ℕ) (F : X → X) (t R : ℝ) :
    t*R ≤ maximum N D m W F t R := le_max_left _ _

theorem sample_le {u : Grid N D m W} (hu : u.valid t) (F : X → X) (R : ℝ) :
    sample F t (u.low t) u.high ≤ maximum N D m W F t R := by
  have he : value F t u = sample F t (u.low t) u.high := if_pos hu
  rw [← he]
  exact (Finset.le_sup' (value F t) (Finset.mem_univ u)).trans (le_max_right _ _)

theorem maximum_le (ht : 0 ≤ t*R) (hb : t*R ≤ U)
    (ha : ∀ u : Grid N D m W, u.valid t → sample F t (u.low t) u.high ≤ U) :
    maximum N D m W F t R ≤ U := by
  apply max_le hb
  apply Finset.sup'_le
  intro u _
  rw [value]
  split
  · exact ha _ ‹_›
  · exact ht.trans hb

theorem sample_bound {g H f J : X} (h : ∀ z : ℝ, |z| ≤ 1 →
    ‖F (trial t g H z) - G (trial t f J z)‖ ≤ δ) :
    sample F t g H ≤ sample G t f J + δ := by
  have hp := h 1 (by simp)
  have hm := h (-1) (by simp)
  have he := (norm_sub_le _ _).trans (add_le_add hp hm)
  rw [sub_sub_sub_comm] at he
  unfold sample
  linarith [norm_sub_norm_le (F (trial t g H 1)-F (trial t g H (-1)))
    (G (trial t f J 1)-G (trial t f J (-1)))]

variable {ω τ γ C r s B : ℝ} {ok : X → Prop}

theorem sample_J (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ Shell.small τ C r) {g : X} (hg : observed (proj N) ok t g)
    (i : Hidden N) : sample (Shell.actual ω r s) t g i.H ≤ actualJ ω r s N ok t := by
  obtain ⟨M,hM⟩ := actual_bounded a h ht hs
  obtain ⟨hp,ep,_⟩ := trial_data hg i le_rfl (z:=1) (by simp)
  obtain ⟨hm,em,_⟩ := trial_data hg i le_rfl (z:=-1) (by simp)
  have hne : (budgets (Shell.actual ω r s) (proj N) ok t).Nonempty :=
    ⟨M,fun _ => 0,fun f hf => by rw [sub_zero];exact hM f hf.1⟩
  apply le_csInf hne
  rintro d ⟨A,hA⟩
  exact (div_le_iff₀' (by norm_num : (0:ℝ) < 2)).mpr
    (pair_le hp hm (ep.trans em.symm) hA)

theorem score_sample {G' : X → Hidden N → X} (s : Tests F (proj N) ok Hidden.H G' t R B) {g : X}
    (hg : observed (proj N) ok t g) (i : Hidden N) :
    t * score G' t g i ≤ sample F t g i.H + t*B := by
  rw [score_scale s.pos]
  have h₁ := signed_estimate (G' g i) (sub_nonneg.mpr hg.1)
    (s.deriv g hg i) (s.change g hg i) (r := sample F t g i.H)
    (by simp [sample,trial];linarith)
  exact h₁.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (sub_le_self _ (norm_nonneg _)) s.error))

end KAM.II.Effective
