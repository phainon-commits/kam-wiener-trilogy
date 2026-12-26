import KAM.I.FitRays

/-! The compact-direction expansion. Positive times suffice, as the compact
set can include both signs. -/
open Filter Topology
namespace KAM.I.Fit
open Wiener (X)
variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
variable {t r c C : ℝ} {d : ℕ} {F T : X → Y}

noncomputable def lowConst (d : ℕ) (c C : ℝ) := 2*C/(2*c)^(d+1)
noncomputable def rayConst (d : ℕ) (c C : ℝ) :=
  max (lowConst d c C * c) ((d+2:ℝ)*C/c^d)

theorem compact_estimate (ht : 0 < t) (hc : 0 < c) (hC : 0 < C) (hT : Continuous T)
    (s : RayShell d t c C F T) (x : X) (hx : ‖x‖ ≤ 1) (N : ℕ) (hN : t*size N ≤ c) :
    ‖F (t • x) - T (t • x)‖ ≤
      (lowConst d c C * (t*size N) + rayConst d c C * (‖x‖ - ‖pref N x‖)) * t^(d+1) := by
  let g := fun i => F (t • pref i x) - T (t • pref i x)
  have h0 : g 0 = 0 := by simp [g,show pref 0 x = 0 by rfl,s.zero]
  have hlim : Tendsto (fun n => g (n+1)) atTop (𝓝 (F (t • x) - T (t • x))) :=
    (s.limit x hx).sub ((hT.tendsto _).comp ((pref_limit x).const_smul t))
  have he (i : ℕ) : inc g i =
      inc (fun n => F (t • pref n x)) i - inc (fun n => T (t • pref n x)) i := by
    unfold inc g
    exact sub_sub_sub_comm _ _ _ _
  have hlo : 0 < lowConst d c C := by unfold lowConst; positivity
  have hi (i : ℕ) (hi : t*size i ≤ c) :
      ‖inc g i‖ ≤ lowConst d c C * (t*size i) * t^(d+1) * mass x i := by
    obtain ⟨f,hf,hz,hs,_⟩ := s.series x hx i
    rw [he]
    exact ray_low ht hc (Nat.cast_pos.mpr (size_pos i)) hi hf (hs hi) hz
  have ha (i : ℕ) (hi' : i < N) :
      ‖inc g i‖ ≤ lowConst d c C * (t*size N) * t^(d+1) * mass x i := by
    have hv : t*size i ≤ t*size N :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (size_mono hi'.le)) ht.le
    exact (hi i (hv.trans hN)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hlo.le)
        (by positivity)) (mass_nonneg _ _))
  have hb (i : ℕ) (_ : N ≤ i) :
      ‖inc g i‖ ≤ rayConst d c C * t^(d+1) * mass x i := by
    rcases le_or_gt (t*size i) c with hl|hh
    · exact (hi i hl).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hl hlo.le).trans
          (le_max_left _ _)) (by positivity)) (mass_nonneg _ _))
    · obtain ⟨f,hf,hz,_,hy⟩ := s.series x hx i
      rw [he]
      exact (ray_high ht hc (Nat.cast_pos.mpr (size_pos i)) hC.le
        (mass_nonneg x i) hh hf (hy hh) hz).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (mass_nonneg _ _))
  apply (split_error N h0 hlim ha hb).trans
  apply (add_le_add (mul_le_of_le_one_right (by positivity)
    ((pref_norm N x).trans hx)) (le_refl _)).trans
  exact le_of_eq (by ring)

theorem compact_unit (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) (hT : Continuous T)
    (s : ∀ t, 0 < t → t ≤ r → RayShell d t c C F T)
    {S : Set X} (hS : IsCompact S) (hu : ∀ x ∈ S, ‖x‖ ≤ 1) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ →
      ∀ x ∈ S, ‖F (t • x) - T (t • x)‖ ≤ ε*t^(d+1) := by
  intro ε hε
  have hl : 0 < lowConst d c C := by unfold lowConst; positivity
  have hb : 0 < rayConst d c C := lt_of_lt_of_le (mul_pos hl hc) (le_max_left _ _)
  obtain ⟨N,hN⟩ := compact_tail hS (show 0 < ε/2/rayConst d c C by positivity)
  have hp : 0 < (size N : ℝ) := Nat.cast_pos.mpr (size_pos N)
  refine ⟨min r (min c (ε/2/lowConst d c C) / size N),by positivity,?_⟩
  intro t ht ht' x hx
  have h := (le_div_iff₀ hp).mp (ht'.trans (min_le_right _ _))
  apply (compact_estimate ht hc hC hT (s t ht (ht'.trans (min_le_left _ _))) x
    (hu x hx) N (h.trans (min_le_left _ _))).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have h1 := (le_div_iff₀' hl).mp (h.trans (min_le_right _ _))
  have h2 := (le_div_iff₀' hb).mp (hN x hx)
  linarith

theorem compact_directions (hr : 0 < r) (hc : 0 < c) (hC : 0 < C) (hT : Continuous T)
    (s : ∀ t, 0 < t → t ≤ r → RayShell d t c C F T)
    {S : Set X} (hS : IsCompact S) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ t, 0 < t → t ≤ δ →
      ∀ x ∈ S, ‖F (t • x) - T (t • x)‖ ≤ ε*t^(d+1) := by
  intro ε hε
  obtain ⟨b,hb⟩ := hS.exists_bound_of_continuousOn (continuous_id.continuousOn)
  let R := max b 1
  have hp : 0 < R := lt_of_lt_of_le one_pos (le_max_right _ _)
  let p : X → X := fun x => R⁻¹ • x
  have hpc : Continuous p := continuous_id.const_smul R⁻¹
  have hu : ∀ x ∈ p '' S, ‖x‖ ≤ 1 := by
    rintro _ ⟨x,hx,rfl⟩
    unfold p
    rw [norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hp,inv_mul_le_iff₀ hp,mul_one]
    exact (hb x hx).trans (le_max_left _ _)
  obtain ⟨δ,hδ,h⟩ := compact_unit hr hc hC hT s (hS.image hpc) hu
    (ε/R^(d+1)) (by positivity)
  refine ⟨δ/R,by positivity,?_⟩
  intro t ht ht' x hx
  have he := h (t*R) (by positivity) ((le_div_iff₀ hp).mp ht') (p x) ⟨x,hx,rfl⟩
  have heq : (t*R) • p x = t • x := by
    unfold p
    rw [mul_smul,smul_inv_smul₀ hp.ne']
  rw [heq] at he
  exact he.trans (le_of_eq (by rw [mul_pow]; field_simp))

end KAM.I.Fit
