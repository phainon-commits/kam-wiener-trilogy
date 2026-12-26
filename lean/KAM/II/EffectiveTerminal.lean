import KAM.II.EffectiveMaximum

/-! Terminal estimate. Separate the finite-force solver error from the grid error. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Shell Recovery
open Wiener (X proj)

def Accurate (u F : X → X) (W : ℕ) (t δ : ℝ) :=
  ∀ f, ‖f‖ ≤ t → proj W f = f → ‖F f - u f‖ ≤ δ

def Stable (u : X → X) (W : ℕ) (t M : ℝ) :=
  ∀ f g, ‖f‖ ≤ t → proj W f = f → ‖g‖ ≤ t → proj W g = g → ‖u f - u g‖ ≤ M * ‖f-g‖

variable {ω τ γ C r s t δ B M : ℝ} {N D m W : ℕ} {ok : X → Prop} {F : X → X}

theorem maximum_upper (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (ho : Matches N m ok)
    (hf : Accurate (actual ω r s) F W t δ) (hδ : 0 ≤ δ)
    (b : ColumnBounds ω r s N ok t B) :
    maximum N D m W F t (rho ω (r-s) N) ≤ t * actualLambda ω r s N ok t +
      B*t^2*rho ω (r-s) N + δ := by
  have hz := (ho 0 (map_zero _)).mpr (sparse_zero _)
  have hub := b.recovery a h ht hs hz
  have hr := a.rho_pos N
  have hb := b.nonneg
  apply maximum_le (by positivity)
  · exact ((mul_le_mul_of_nonneg_left (b.tests a h ht hs hz).rho_le ht.le).trans
      (le_add_of_nonneg_right (by positivity))).trans (le_add_of_nonneg_right hδ)
  intro u hu
  obtain ⟨hg,i,hi,he⟩ := Grid.data ho hu
  rw [← he]
  refine le_trans (sample_bound (G := actual ω r s) (J := i.H) (f := u.low t) ?_)
    (add_le_add ((sample_J a h ht hs hg i).trans (hub.2.1.trans hub.2.2)) le_rfl)
  intro z hz'
  obtain ⟨h1,_,h2⟩ := trial_data hg i hi hz'
  exact hf _ h1.1 h2

theorem sample_round (ht : 0 < t) (hD : 0 < D) (ho : Matches N m ok)
    (hf : Accurate (actual ω r s) F W t δ)
    (hm : Stable (actual ω r s) W t M) (hM : 0 ≤ M)
    {g : X} (hg : observed (proj N) ok t g) {i : Hidden N} (hi : i.L ≤ W) (R : ℝ) :
    sample (actual ω r s) t g i.H ≤ maximum N D m W F t R +
      (M*((10*N+4:ℝ)*t/D) + δ) := by
  obtain ⟨u,hu,hh⟩ := grid_cover ht hD ho hg i hi
  obtain ⟨hg',j,hj,he⟩ := Grid.data ho hu
  refine le_trans (sample_bound ?_) (add_le_add (sample_le hu F R) le_rfl)
  intro z hz
  obtain ⟨h1,_,h2⟩ := trial_data hg i hi hz
  obtain ⟨h3,_,h4⟩ := trial_data hg' j hj hz
  rw [he] at h3 h4
  refine (norm_sub_le_norm_sub_add_norm_sub _
    (actual ω r s (trial t (u.low t) u.high z)) _).trans (add_le_add ?_ ?_)
  · exact (hm _ _ h1.1 h2 h3.1 h4).trans (mul_le_mul_of_nonneg_left (hh z hz) hM)
  · rw [norm_sub_rev];exact hf _ h3.1 h4

def Discard (ω r s : ℝ) (N W : ℕ) (t B : ℝ) :=
  ∀ g : X, ‖g‖ ≤ t → proj N g = g → ∀ i : Hidden N, W < i.L →
    ‖Hidden.v ω r s g i‖ ≤ rho ω (r-s) N + B*t*rho ω (r-s) N

theorem maximum_lower (a : Assumptions ω τ γ r s) (h : Regime ω τ γ C r)
    (ht : 0 < t) (hs : t ≤ small τ C r) (hD : 0 < D) (ho : Matches N m ok)
    (hf : Accurate (actual ω r s) F W t δ) (hδ : 0 ≤ δ)
    (hm : Stable (actual ω r s) W t M) (hM : 0 ≤ M)
    (b : ColumnBounds ω r s N ok t B) (hc : Discard ω r s N W t B) :
    t * actualLambda ω r s N ok t ≤ maximum N D m W F t (rho ω (r-s) N) +
      (M*((10*N+4:ℝ)*t/D) + δ) + B*t^2*rho ω (r-s) N := by
  have hz := (ho 0 (map_zero _)).mpr (sparse_zero _)
  have hb := b.tests a h ht hs hz
  have hn : (scores (Hidden.v (N:=N) ω r s) (proj N) ok t).Nonempty :=
    ⟨_,0,Classical.arbitrary (Hidden N),hb.zero,rfl⟩
  apply (le_div_iff₀' ht).mp
  apply csSup_le hn
  rintro _ ⟨g,i,hg,rfl⟩
  rw [le_div_iff₀' ht]
  by_cases hi : i.L ≤ W
  · exact (score_sample hb hg i).trans (add_le_add
      (sample_round ht hD ho hf hm hM hg hi _) (le_of_eq (by ring)))
  have he : score (Hidden.v ω r s) t g i ≤ ‖Hidden.v ω r s g i‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ (by positivity))
  have hu := mul_le_mul_of_nonneg_left (he.trans (hc g hg.1 hg.2.2 i (lt_of_not_ge hi))) ht.le
  rw [mul_add,show t*(B*t*rho ω (r-s) N) = B*t^2*rho ω (r-s) N by ring] at hu
  exact hu.trans (add_le_add ((base_le N D m W F t _).trans
    (le_add_of_nonneg_right (by positivity))) le_rfl)

end KAM.II.Effective
