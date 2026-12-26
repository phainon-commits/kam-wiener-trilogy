import KAM.II.EffectivePhase
import KAM.II.EffectiveSparse

/-! Sparse grids using padded lists, so that no support outside the list can occur. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I
open Wiener (X proj)

abbrev Slot (N D : ℕ) := Fin (N+1) × Fin (D+1) × Phase D
abbrev Code (N D m : ℕ) := Fin m → Slot N D

variable {N D m : ℕ} {t : ℝ}
def atom (t : ℝ) (u : Slot N D) : X :=
  (t * u.2.1.val / D) • cosine u.1.val (phase u.2.2) (phase_unit _)
def force (t : ℝ) (c : Code N D m) : X := ∑ j, atom t (c j)

theorem force_proj (t : ℝ) (c : Code N D m) : proj N (force t c) = force t c := by
  unfold force
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold atom
  rw [map_smul]
  by_cases hp : 0 < (c i).1.val
  · rw [← cosine_proj hp (phase (c i).2.2),proj_embed (Nat.le_of_lt_succ (c i).1.isLt)]
  · simp [cosine,hp]

theorem force_sparse (t : ℝ) (c : Code N D m) : Sparse m (force t c) := by
  refine ⟨Finset.univ.image (fun i => (c i).1.val),
    Finset.card_image_le.trans (by simp),?_⟩
  intro j hj hn
  by_contra hh
  apply hn
  change (∑ i, atom t (c i) : X).val (j:ℤ) = 0
  rw [Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have hne : (c i).1.val ≠ j := fun he => hh (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he⟩)
  by_cases hp : 0 < (c i).1.val
  · change (t * (c i).2.1.val / D) •
      (cosine (c i).1.val (phase (c i).2.2) (phase_unit _)).val (j:ℤ) = 0
    rw [cosine_apply hp,if_neg (by omega),if_neg (by omega),smul_zero]
  · simp [atom,cosine,hp]

theorem quantize (ht : 0 < t) (hD : 0 < D) {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t) :
    ∃ j : Fin (D+1), 0 ≤ t*j.val/D ∧ t*j.val/D ≤ a ∧ a-t*j.val/D ≤ t/D := by
  let u := a*D/t
  have h₀ : 0 ≤ u := by unfold u;positivity
  have h₁ := Nat.floor_le h₀
  have h₂ := Nat.lt_floor_add_one u
  have hu : u ≤ D := (div_le_iff₀ ht).mpr (by
    rw [mul_comm (D:ℝ)];exact mul_le_mul_of_nonneg_right hat (by positivity))
  have hn : ⌊u⌋₊ ≤ D := Nat.cast_le.mp (h₁.trans hu)
  refine ⟨⟨_,Nat.lt_succ_of_le hn⟩,by positivity,?_,?_⟩
  · rw [div_le_iff₀ (by positivity : 0 < (D:ℝ))]
    exact (le_div_iff₀' ht).mp h₁
  · have h₃ := (div_lt_iff₀ ht).mp h₂
    change a-t*↑⌊u⌋₊/D ≤ t/D
    rw [sub_le_iff_le_add,← add_div,le_div_iff₀ (by positivity : 0 < (D:ℝ))]
    linarith

theorem atom_cover (ht : 0 < t) (hD : 0 < D) {a : ℝ} (ha : 0 ≤ a) (hat : a ≤ t)
    {L : ℕ} (hL : 0 < L) (hn : L ≤ N) (z : ℂ) (hz : ‖z‖ = 1) :
    ∃ u : Slot N D, ‖atom t u‖ ≤ a ∧ ‖atom t u - a • cosine L z hz‖ ≤ 5*t/D := by
  obtain ⟨p,hp⟩ := phase_cover hD hz
  obtain ⟨j,hj,hj',h₀⟩ := quantize ht hD ha hat
  let c := cosine L (phase p) (phase_unit _)
  let b := t*j.val/D
  refine ⟨(⟨L,Nat.lt_succ_of_le hn⟩,j,p),?_,?_⟩
  · change ‖b • c‖ ≤ a
    rw [norm_smul,Real.norm_of_nonneg hj,cosine_norm hL,mul_one]
    exact hj'
  · change ‖b • c - a • cosine L z hz‖ ≤ 5*t/D
    refine (norm_sub_le_norm_sub_add_norm_sub _ (a • c) _).trans ?_
    rw [← sub_smul,← smul_sub,norm_smul,norm_smul,Real.norm_of_nonneg ha,
      Real.norm_eq_abs,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr hj'),cosine_norm hL,
      cosine_distance hL,mul_one]
    exact (add_le_add h₀ (mul_le_mul hat hp (norm_nonneg _) ht.le)).trans_eq (by ring)

theorem force_empty (t : ℝ) (N D m : ℕ) : ∃ c : Code N D m, force t c = 0 := by
  refine ⟨fun _ => (0,0,0,0),?_⟩
  simp [force,atom]

theorem force_cons (t : ℝ) (u : Slot N D) (c : Code N D m) :
    force t (Fin.cons u c : Code N D (m+1)) = atom t u + force t c := by
  unfold force
  rw [Fin.sum_univ_succ]
  simp

theorem force_cover (ht : 0 < t) (hD : 0 < D)
    {L : ℕ} (hL : L ≤ N) (f : X) (hf : ‖f‖ ≤ t) (hp : proj L f = f) (hs : Sparse m f) :
    ∃ c : Code N D m, ‖force t c‖ ≤ ‖f‖ ∧ ‖force t c - f‖ ≤ L * (5*t/D) := by
  induction L generalizing f m with
  | zero =>
    obtain ⟨c,hc⟩ := force_empty t N D m
    exact ⟨c,by simp [hc],by simp [hc,empty_prefix hp]⟩
  | succ j ih =>
    by_cases hz : f.val (j+1:ℕ) = 0
    · obtain ⟨c,hc,he⟩ := ih (by omega) f hf (lower_prefix hp hz) hs
      exact ⟨c,hc,he.trans (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (Nat.le_succ j)) (by positivity))⟩
    have hm := hs.pos hz
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    have hb := Wiener.proj_norm j f
    obtain ⟨c,hc,he⟩ := ih (by omega) (proj j f) (hb.trans hf) (Fit.nested le_rfl _) (hs.drop hz)
    obtain ⟨z,hz',hEq⟩ := increment_formula j f
    rw [hp] at hEq
    let a := ‖f‖ - ‖proj j f‖
    obtain ⟨u,hu,hu'⟩ := atom_cover ht hD (sub_nonneg.mpr hb)
      ((sub_le_self _ (norm_nonneg _)).trans hf) (Nat.succ_pos _) hL z hz'
    refine ⟨Fin.cons u c,?_,?_⟩
    · rw [force_cons]
      exact (norm_add_le _ _).trans ((add_le_add hu hc).trans_eq (sub_add_cancel _ _))
    · rw [force_cons,show atom t u + force t c - f =
          (atom t u - a • cosine (j+1) z hz') + (force t c - proj j f) by
        conv_lhs => rhs;rw [hEq]
        unfold a;abel]
      exact (norm_add_le _ _).trans ((add_le_add hu' he).trans_eq (by push_cast;ring))

end KAM.II.Effective
