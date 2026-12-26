import KAM.I.ShellRows

/-! Tail bound for arbitrary, not necessarily dyadic, cutoffs. -/
noncomputable section
namespace KAM.I.Fit
open Grid Envelope Filter Topology
open Strip (K phi)
open Wiener (X proj)
open Jet (Forms Extends)

variable {ω r s t c B : ℝ} {n j : ℕ}

theorem beyond_bounds {A : ℝ} (hb : BddAbove (Set.range (H n (K ω A))))
    (hj : j ≤ n) (N : ℕ) :
    0 ≤ beyond j (K ω A) N ∧ ∀ i, N < size i →
      (size i : ℝ)^j * phi ω A (size i) ≤ beyond j (K ω A) N := by
  have h := Strip.K_weight ω A
  have h' : BddAbove (Set.range (fun q : ℕ => if N < q then H j (K ω A) q else 0)) := by
    obtain ⟨U,hu⟩ := hb
    refine ⟨U,?_⟩
    rintro _ ⟨q,rfl⟩
    apply le_trans _ (hu (Set.mem_range_self q))
    dsimp only
    split
    · exact h.mono hj q
    · exact (h.derived n).nonneg q
  have hp : 0 ≤ beyond j (K ω A) N := by
    simpa [beyond] using le_ciSup h' 0
  refine ⟨hp,?_⟩
  intro i hi
  have hi' := size_pos i
  apply scaled_sup_le (by positivity)
  intro q
  split_ifs with hq
  · have he : size i ≤ q := by exact_mod_cast hq
    apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq j)
      (h.nonneg _)).trans
    simpa only [beyond,H,if_pos (hi.trans_le he)] using le_ciSup h' q
  · rwa [mul_zero]

theorem pref_commute (N i : ℕ) (x : X) :
    pref i (proj N x) = proj N (pref i x) := by
  rw [pref_eq,pref_eq]
  apply Subtype.ext
  apply lp.ext
  funext k
  simp only [Wiener.proj_apply]
  split_ifs <;> rfl

theorem mass_proj (N i : ℕ) (x : X) : mass (proj N x) i ≤ mass x i := by
  unfold mass
  rw [pref_commute,pref_commute,← map_sub]
  exact Wiener.proj_norm _ _

theorem pref_fixed {i N : ℕ} (h : size i ≤ N) (x : X) :
    pref (i+1) (proj N x) = pref (i+1) x ∧ pref i (proj N x) = pref i x := by
  refine ⟨nested h _,?_⟩
  cases i with
  | zero => rfl
  | succ i => exact nested ((size_mono (Nat.le_succ i)).trans h) _

variable {F : X → X} {G : X → ℕ → ℝ} {A : Forms}

theorem DiskData.row_upper (h : DiskData ω r s c t
    (fun x i => B * mass x i * phi ω (r-s) (size i)) G F)
    (hw : Irrational ω) (hs : 0 ≤ s) (hc : 0 < c) (hc' : c ≤ 1)
    (hb : BddAbove (Set.range (H n (K ω (r-s))))) (hB : 0 < B)
    (hj : j ≤ n) (he : Extends ω r s (j+1) (fun x => diag A x (j+1)))
    (N : ℕ) (x : X) (hx : ‖x‖ ≤ 1) :
    ‖diag A x (j+1) - diag A (proj N x) (j+1)‖ ≤
      (2*(c⁻¹)^n*B) * beyond j (K ω (r-s)) N := by
  let g y := diag A y (j+1)
  let D := (c⁻¹)^n*B*beyond j (K ω (r-s)) N
  obtain ⟨hN,hφ⟩ := beyond_bounds hb hj N
  have hD : 0 ≤ D := by unfold D; positivity
  have step (i : ℕ) (hi : N < size i) (y : X) (hy : ‖y‖ ≤ 1) :
      ‖inc (fun k => g (pref k y)) i‖ ≤ D * mass y i := by
    apply (h.co_increment hw hs hc he hy i).trans
    have hs' := size_pos i
    have hp := Strip.phi_pos hw ((Strip.K_weight ω (r-s)).bdd hb) (size i)
    have hm := mass_nonneg y i
    have ha : ((size i:ℝ) / (2*c))^j ≤ ((size i:ℝ)/c)^j :=
      pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_left (by positivity) hc
        (by linarith)) j
    have hcj : (c⁻¹)^j ≤ (c⁻¹)^n :=
      pow_le_pow_right₀ ((one_le_inv₀ hc).mpr hc') hj
    refine (mul_le_mul_of_nonneg_right ha (by positivity)).trans ?_
    rw [div_eq_mul_inv,mul_pow]
    have hbound := mul_le_mul hcj (hφ i hi) (by positivity) (by positivity)
    have hz := mul_le_mul_of_nonneg_right hbound (show 0 ≤ B * mass y i by positivity)
    unfold D
    linarith
  have hg := Jet.diag_continuous A (j+1)
  have hF y : Tendsto (fun k => g (pref (k+1) y)) atTop (𝓝 (g y)) :=
    (hg.tendsto y).comp (pref_limit y)
  suffices bound : ‖g x - g (proj N x)‖ ≤ (2*D)*‖x‖ by
    have h' := bound.trans (mul_le_of_le_one_right (by positivity) hx)
    exact h'.trans_eq (by unfold D; ring)
  apply telescope (F := fun k => g (pref k x)) (T := fun k => g (pref k (proj N x)))
    rfl (hF x) (hF (proj N x))
  intro i
  by_cases hi : N < size i
  · have h₁ := step i hi x hx
    have h₂ := (step i hi (proj N x) ((Wiener.proj_norm _ _).trans hx)).trans
      (mul_le_mul_of_nonneg_left (mass_proj N i x) hD)
    exact (norm_sub_le _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))
  obtain ⟨h₁,h₂⟩ := pref_fixed (le_of_not_gt hi) x
  simp only [inc,h₁,h₂,sub_self,norm_zero]
  exact mul_nonneg (by positivity) (mass_nonneg _ _)

end KAM.I.Fit
