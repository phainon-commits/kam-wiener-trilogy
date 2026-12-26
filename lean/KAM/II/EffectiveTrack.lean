import KAM.II.EffectivePlan

/-! Continuation along the radial segment with exactly one polynomial update per node. -/
noncomputable section
namespace KAM.II.Effective
open KAM.I Strip Newton
open Wiener (X proj)
variable {ω τ γ C r s t δ : ℝ} {W K n H : ℕ} {f : X}

def node (H j : ℕ) (f : X) : X := ((j:ℝ)/H) • f

def track (ω r : ℝ) (W K n H : ℕ) (f : X) : ℕ → Strip.Seq :=
  Nat.rec (motive := fun _ => Strip.Seq) 0 (fun j v =>
    advance ω W K n (Jet.unpack r (node H (j+1) f)) v)

def solve (ω r s : ℝ) (W K n H : ℕ) (f : X) : X :=
  Wiener.realProj (Fit.chart s (track ω r W K n H f H))

theorem track_succ (j : ℕ) :
    track ω r W K n H f (j+1) = advance ω W K n (Jet.unpack r (node H (j+1) f))
      (track ω r W K n H f j) := rfl

theorem track_support (j : ℕ) :
    Jet.Supported (Wiener.indices K) (track ω r W K n H f j) ∧ track ω r W K n H f j 0 = 0 := by
  cases j with
  | zero => exact ⟨fun _ _ => rfl,rfl⟩
  | succ j =>
    rw [track_succ,advance]
    exact ⟨project_support _ _,project_zero _ _⟩

theorem node_norm (hH : 0 < H) {j : ℕ} (hj : j ≤ H) (f : X) : ‖node H j f‖ ≤ ‖f‖ := by
  rw [node,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_left (norm_nonneg _)
    ((div_le_iff₀ (by positivity)).mpr (by simpa using (Nat.cast_le (α:=ℝ)).mpr hj))

theorem node_proj (hp : proj W f = f) (j : ℕ) : proj W (node H j f) = node H j f := by
  rw [node,map_smul,hp]

theorem node_step (hf : ‖f‖ ≤ 1) (H j : ℕ) :
    ‖node H j f-node H (j+1) f‖ ≤ (H:ℝ)⁻¹ := by
  rw [node,node,← sub_smul,norm_smul,← sub_div,Nat.cast_add,Nat.cast_one,
    show (j:ℝ)-(↑j+1) = -1 by ring,neg_div,one_div,norm_neg,
    Real.norm_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) hf

theorem input_axis (hs : 0 ≤ s) (f : X) : size 0 (Jet.unpack s f) ≤ ‖f‖ := by
  rw [Jet.unpack_norm s]
  have h : Summable (fun k => Wiener.weight s k * ‖Jet.unpack s f k‖) :=
    Wiener.mem_coeff (Wiener.weight_pos s) f.val
  have he (k) : mass 0 (Jet.unpack s f) k ≤ Wiener.weight s k * ‖Jet.unpack s f k‖ := by
    rw [mass,weight_real]
    exact mul_le_mul_of_nonneg_right (Wiener.weight_ge_one hs _) (norm_nonneg _)
  exact (Summable.of_nonneg_of_le (mass_nonneg _ _) he h).tsum_le_tsum he h

theorem Plan.track_error (p : Plan τ C r s W K n H δ)
    (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (hf : ‖f‖ ≤ t) (hp : proj W f = f) (ht : t ≤ 1) (ht' : t ≤ Shell.small τ C r)
    (j : ℕ) (hj : j ≤ H) :
    size 0 (track ω r W K n H f j - axis ω r s (node H j f)) ≤ δ ∧
    Mem 0 (track ω r W K n H f j - axis ω r s (node H j f)) := by
  have h₀ (i) (hi : i ≤ H) := (node_norm p.steps hi f).trans hf
  have h₁ (i) := node_proj (H:=H) hp i
  have h₂ (i) (hi : i ≤ H) := (finite_prefix h a.irr a.out p.window
    ((h₀ i hi).trans ht') (h₁ i)).1
  induction j with
  | zero =>
    rw [show track ω r W K n H f 0 = 0 by rfl,axis,node,Nat.cast_zero,zero_div,zero_smul,
      Shell.actual_zero a.irr,map_zero,sub_zero,size_zero]
    exact ⟨p.pos.le,mem_zero _⟩
  | succ j ih =>
    have hi := Nat.le_of_succ_le hj
    have hu := h₂ (j+1) hj
    have hw := p.window
    have hpos : 0 ≤ (1/32:ℝ)/W := by positivity
    have hm := (((h₂ j hi).mem.restrict hpos).1.sub (hu.mem.restrict hpos).1).1
    have hgap : size 0 (axis ω r s (node H j f) - axis ω r s (node H (j+1) f)) ≤ δ := by
      rw [axis,axis,← map_sub]
      have he := stable a h ht' hw _ _ (h₀ j hi) (h₁ _) (h₀ _ hj) (h₁ _)
      have hM := factor_pos τ C h.positive a.out
      exact (input_axis a.out _).trans (he.trans ((mul_le_mul_of_nonneg_left
        (node_step (hf.trans ht) H j) (by positivity)).trans p.step))
    obtain ⟨he,hm'⟩ := ih hi
    have hsum := (hm'.add hm).2.trans (add_le_add he hgap)
    rw [sub_add_sub_cancel,← two_mul] at hsum
    rw [track_succ]
    exact p.step_error a h ((h₀ _ hj).trans ht) (h₁ _) hu (Jet.unpack_real s _).2
      (track_support j).1 (track_support j).2 hsum

theorem chart_dist {v : Strip.Seq} (hv : Wiener.Mem (Wiener.weight s) v) (y : X) :
    ‖Wiener.realProj (Fit.chart s v) - y‖ ≤ Wiener.size (Wiener.weight s) (Jet.unpack s y - v) := by
  have hc : Wiener.coeff (Wiener.weight s) (Fit.chart s v) = v := by
    have he := Fit.chart_coeff s (Wiener.pack (Wiener.weight_pos s) hv)
    rw [Wiener.coeff_pack] at he
    rw [he,Wiener.coeff_pack]
  have hi := Wiener.realProj_norm (y.val - Fit.chart s v)
  rw [map_sub,Wiener.realProj_embed,norm_sub_rev,Wiener.norm_sub (Wiener.weight_pos s),hc] at hi
  exact hi

theorem Plan.accurate (p : Plan τ C r s W K n H δ)
    (a : Assumptions ω τ γ r s) (h : Shell.Regime ω τ γ C r)
    (ht : t ≤ 1) (ht' : t ≤ Shell.small τ C r) :
    Accurate (Shell.actual ω r s) (solve ω r s W K n H) W t (((W:ℝ)^prec r s)⁻¹) := by
  intro f hf hp
  have he := (p.track_error a h hf hp ht ht' H le_rfl).1
  have hH := p.steps
  rw [node,div_self (by positivity : (H:ℝ) ≠ 0),one_smul] at he
  have hu := (finite_prefix h a.irr a.out p.window (hf.trans ht') hp).1
  obtain ⟨hv,hz⟩ := track_support (ω:=ω) (r:=r) (W:=W) (K:=K) (n:=n) (H:=H) (f:=f) H
  have hi := p.restart_error hu hv hz (he.trans (by linarith [p.pos]))
  have hm := (hu.mem.restrict p.width_le).1
  have hk : 0 < (K:ℝ) := by exact_mod_cast p.cutoff
  have hh := (Shell.poly_weight a.out hk (hm.sub (hv.mem _)).1
    (by rw [Pi.sub_apply,hu.normalized,hz,sub_zero])).2
  have h₀ := Shell.conversion_pos a.out
  exact (chart_dist (Shell.poly_weight a.out hk (hv.mem _) hz).1 _).trans
    (hh.trans ((mul_le_mul_of_nonneg_left hi (by positivity)).trans p.finish))

end KAM.II.Effective
