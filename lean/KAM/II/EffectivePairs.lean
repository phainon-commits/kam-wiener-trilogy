import KAM.II.EffectiveCount
import KAM.II.ActualRecovery

/-! Two opposite feasible inputs at a grid point. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Recovery
open Wiener (X proj)
variable {N D m W : ℕ} {t : ℝ} {g f : X} {ok : X → Prop}

def trial (t : ℝ) (g H : X) (z : ℝ) := g + (z*(t-‖g‖)) • H

def sample (F : X → X) (t : ℝ) (g H : X) :=
  ‖F (trial t g H 1) - F (trial t g H (-1))‖ / 2

def Grid.low (u : Grid N D m W) (t : ℝ) := force t u.1
def Grid.high (u : Grid N D m W) := cosine u.2.1.val (phase u.2.2) (phase_unit _)
def Grid.valid (u : Grid N D m W) (t : ℝ) := ‖u.low t‖ ≤ t ∧ N < u.2.1.val

def Matches (N m : ℕ) (ok : X → Prop) :=
  ∀ f : X, proj N f = f → (ok f ↔ Sparse m f)

theorem all_match (N : ℕ) : Matches N N (fun _ => True) :=
  fun _ hp => ⟨fun _ => sparse_proj hp,fun _ => trivial⟩

theorem sparse_match (N m : ℕ) : Matches N (min N m) (Sparse m) := by
  intro f hp
  rcases le_total N m with h|h
  · rw [min_eq_left h]
    refine ⟨fun _ => sparse_proj hp,?_⟩
    rintro ⟨S,hS,h'⟩
    exact ⟨S,hS.trans h,h'⟩
  · rw [min_eq_right h]

theorem trial_data (hg : observed (proj N) ok t g) (i : Hidden N)
    (hi : i.L ≤ W) {z : ℝ} (hz : |z| ≤ 1) :
    feasible (proj N) ok t (trial t g i.H z) ∧
    proj N (trial t g i.H z) = g ∧ proj W (trial t g i.H z) = trial t g i.H z := by
  have he : |z*(t-‖g‖)| ≤ t-‖g‖ := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hg.1)]
    exact mul_le_of_le_one_left (sub_nonneg.mpr hg.1) hz
  obtain ⟨ha,hb⟩ := hidden_feasible hg ((real_prefix N).unit i) ((real_prefix N).low i) he
  have hp := proj_embed (i.high.le.trans hi) g
  rw [hg.2.2] at hp
  have hh := proj_embed hi i.H
  rw [(real_prefix N).high] at hh
  refine ⟨ha,hb,?_⟩
  rw [trial,map_add,map_smul,hp,hh]

theorem Grid.data (ho : Matches N m ok) {u : Grid N D m W} (hu : u.valid t) :
    observed (proj N) ok t (u.low t) ∧
    ∃ i : Hidden N, i.L ≤ W ∧ i.H = u.high :=
  ⟨⟨hu.1,(ho _ (force_proj _ _)).mpr (force_sparse _ _),force_proj _ _⟩,
    ⟨⟨_,hu.2,_,phase_unit u.2.2⟩,Nat.le_of_lt_succ u.2.1.isLt,rfl⟩⟩

theorem trial_dist (hg : ‖g‖ ≤ t) {H J : X} (hJ : ‖J‖ ≤ 1)
    {z : ℝ} (hz : |z| ≤ 1) :
    ‖trial t g H z - trial t f J z‖ ≤ 2 * ‖g-f‖ + t * ‖H-J‖ := by
  rw [trial,trial,add_sub_add_comm]
  refine (norm_add_le _ _).trans ?_
  have h₁ := norm_sub_le_norm_sub_add_norm_sub ((z*(t-‖g‖)) • H) ((z*(t-‖g‖)) • J)
    ((z*(t-‖f‖)) • J)
  rw [← smul_sub,← sub_smul,← mul_sub,sub_sub_sub_cancel_left,norm_smul,norm_smul,
    norm_mul,norm_mul,Real.norm_eq_abs,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (sub_nonneg.mpr hg)] at h₁
  have h₂ := mul_le_of_le_one_left (sub_nonneg.mpr hg) hz
  have h₃ := mul_le_of_le_one_left (abs_nonneg (‖f‖-‖g‖)) hz
  have h₄ := (abs_norm_sub_norm_le f g).trans_eq (norm_sub_rev f g)
  have h₅ := mul_le_mul_of_nonneg_right (h₂.trans (sub_le_self _ (norm_nonneg g))) (norm_nonneg (H-J))
  have h₆ := mul_le_of_le_one_right (mul_nonneg (abs_nonneg z) (abs_nonneg (‖f‖-‖g‖))) hJ
  linarith

theorem grid_cover (ht : 0 < t) (hD : 0 < D) (ho : Matches N m ok)
    (hg : observed (proj N) ok t g) (i : Hidden N) (hi : i.L ≤ W) :
    ∃ u : Grid N D m W, u.valid t ∧ ∀ z : ℝ, |z| ≤ 1 →
      ‖trial t g i.H z - trial t (u.low t) u.high z‖ ≤ (10*N+4:ℝ)*t/D := by
  obtain ⟨p,hp⟩ := phase_cover hD i.unit
  obtain ⟨c,hc,he⟩ := force_cover ht hD (le_refl N) g hg.1 hg.2.2
    ((ho g hg.2.2).mp hg.2.1)
  let u : Grid N D m W := (c,⟨i.L,Nat.lt_succ_of_le hi⟩,p)
  refine ⟨u,⟨hc.trans hg.1,i.high⟩,?_⟩
  intro z hz
  have hh : ‖u.high‖ = 1 := cosine_norm i.pos _ _
  have hv : ‖i.H-u.high‖ ≤ 4/D := by
    rw [norm_sub_rev]
    exact (cosine_distance i.pos _ _ _ _).le.trans hp
  rw [norm_sub_rev] at he
  exact (trial_dist hg.1 hh.le hz).trans
    ((add_le_add (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℝ) ≤ 2))
      (mul_le_mul_of_nonneg_left hv ht.le)).trans_eq (by ring))

end KAM.II.Effective
