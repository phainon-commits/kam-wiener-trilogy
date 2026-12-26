import KAM.III.PairLoudAlongPath

noncomputable section
namespace KAM.III.History.Loud
open Filter Set

universe u
variable {ι : Type*} {E F G : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G]

/-- A straight segment in the periodic arguments, controlled in fixed derivative norms. -/
theorem IteratedBudget.paths_difference {n : ℕ} {f : F → G} {g v : E → F} {A B C : ℝ}
    (hf : IteratedBudget (n+1) A f) (hg : IteratedBudget n B g) (hv : IteratedBudget n C v)
    (hC : C ≤ 1) (x₀ : F) :
    IteratedBudget n (binomBudget n*n.factorial*(B+2)^n*A*C)
      (fun x => f (x₀+g x+v x)-f (x₀+g x)) := by
  let f' := fderiv ℝ f
  let H (t : ℝ) (x : E) := f' (x₀+g x+t • v x) (v x)
  have hDiff : ContDiff ℝ n f' := hf.fderiv_general.1
  have hPath : ContDiff ℝ n (fun z : ℝ×E => x₀+g z.2+z.1 • v z.2) :=
    (contDiff_const.add (hg.1.comp contDiff_snd)).add (contDiff_fst.smul (hv.1.comp contDiff_snd))
  have hAll : ContDiff ℝ n (fun z : ℝ×E => H z.1 z.2) :=
    (hDiff.comp hPath).clm_apply (hv.1.comp contDiff_snd)
  have hB : 1 ≤ B+2 := by linarith only [hg.nonneg]
  have hSlice (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) :
      IteratedBudget n (binomBudget n*n.factorial*(B+2)^n*A*C) (H t) := by
    have hG := hg.add (hv.const_smul t)
    have hD j (hj : 1 ≤ j) (hj' : j ≤ n) x :
        ‖iteratedFDeriv ℝ j (fun x => x₀+g x+t • v x) x‖ ≤ B+2 := by
      rw [show (fun x => x₀+g x+t • v x) = (fun _ : E => x₀)+(g+(fun x => t • v x)) by
        funext x
        simp only [Pi.add_apply,add_assoc]]
      have hG' : ContDiff ℝ j (g+(fun x => t • v x)) := hG.1.of_le (by exact_mod_cast hj')
      rw [iteratedFDeriv_add contDiff_const hG',iteratedFDeriv_const_of_ne (by omega : j ≠ 0),zero_add]
      have H := hG.2 j hj' x
      refine H.trans ?_
      rw [Real.norm_eq_abs,abs_of_nonneg ht.1.le]
      linarith only [mul_le_of_le_one_left hv.nonneg ht.2,hC]
    have hF := hf.fderiv_general.comp ((contDiff_const.add hg.1).add (hv.1.const_smul t)) hB hD
    exact (hF.clm_apply hv).mono (le_of_eq (by ring))
  have hI := interval_budget n (f:=H) (fun t => hAll.comp (contDiff_const.prodMk contDiff_id))
    (fun j hj x => slice_iterated_continuous hAll hj x) (fun t ht j hj x => (hSlice t ht).2 j hj x)
  have he (x : E) : f (x₀+g x+v x)-f (x₀+g x) = ∫ t in (0:ℝ)..1, H t x := by
    have h := profile_shift_eq (hf.1.of_le (by norm_cast; omega)) (x₀+g x) (v x)
    simpa only [H,f'] using h
  rwa [funext he]

theorem ProfilePower.paths_difference {l : Filter ι} {U : ι → ℝ}
    {f : ι → F → G} {g v : ι → E → F} {a b c : ℝ}
    (hU : Tendsto U l atTop) (hf : ProfilePower l U f a)
    (hg : ProfilePower l U g b) (hv : ProfilePower l U v c)
    (hb : b ≤ 0) (hc : c < 0) (x₀ : ι → F) :
    ProfilePower l U (fun i x => f i (x₀ i+g i x+v i x)-f i (x₀ i+g i x)) (a+c) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf (n+1)
  obtain ⟨B,hB,hgb⟩ := (hg.weaken (hU.eventually (eventually_ge_atTop 1)) hb) n
  obtain ⟨C,hC,hvb⟩ := hv n
  refine ⟨binomBudget n*n.factorial*(B+2)^n*A*C,by positivity [binomBudget_nonneg n],?_⟩
  filter_upwards [ha,hgb,hvb,pow_eventual_le_one hU (B:=C) hc,hU.eventually (eventually_gt_atTop (0:ℝ))]
    with i ha hg hv hc' hi
  rw [Real.rpow_zero,mul_one] at hg
  exact (ha.paths_difference hg hv hc' (x₀ i)).mono (le_of_eq (by rw [Real.rpow_add hi]; ring))

end KAM.III.History.Loud
