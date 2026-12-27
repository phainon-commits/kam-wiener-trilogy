import KAM.Supplement.VarFrozen

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile Filter Set MeasureTheory
open scoped Topology

theorem varAmplitude_distance_continuous {s : ℕ} (c : Fin s → ℂ) :
    Continuous (fun a : Fin s → ℂ =>
      KAM.III.Profile.mass * ∑ i, (‖a i-c i‖+‖a i-c i‖)) := by
  apply continuous_const.mul
  apply continuous_finsetSum
  intro i _
  have h : Continuous (fun a : Fin s → ℂ => ‖a i-c i‖) :=
    ((continuous_apply i).sub continuous_const).norm
  exact h.add h

theorem varArray_score_continuous {s : ℕ} (b : ℤ) (f : VarFreq s) :
    Continuous (fun a => B b (varArray f a)) := by
  refine continuous_iff_continuousAt.2 fun c => ?_
  have h := (varAmplitude_distance_continuous c).continuousAt (x:=c)
  have h₀ : Tendsto (fun a : Fin s → ℂ =>
      KAM.III.Profile.mass * ∑ i, (‖a i-c i‖+‖a i-c i‖)) (𝓝 c) (𝓝 0) := by
    simpa using h.tendsto
  rw [ContinuousAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [(tendsto_order.1 h₀).2 ε hε] with a ha
  rw [Real.dist_eq]
  exact (varArray_score_diff f a c b).trans_lt ha

def varAmplitudeBox {s : ℕ} (M : Fin s → ℝ) : Set (Fin s → ℂ) :=
  Set.pi Set.univ fun i => Metric.closedBall 0 (M i)

theorem varAmplitudeBox_compact {s : ℕ} (M : Fin s → ℝ) :
    IsCompact (varAmplitudeBox M) := by
  simpa [varAmplitudeBox,Set.pi] using (isCompact_pi_infinite
    (s:=fun i : Fin s => Metric.closedBall (0:ℂ) (M i)) (fun _ => isCompact_closedBall _ _))

theorem varAmplitudeBox_mem {s : ℕ} {M : Fin s → ℝ} {a : Fin s → ℂ} :
    a ∈ varAmplitudeBox M ↔ ∀ i, ‖a i‖ ≤ M i := by
  simp [varAmplitudeBox,Metric.mem_closedBall,dist_zero_right]

theorem varFrozen_avg_max {s : ℕ} (a : Fin s → ℂ) (b : ℤ) (f : VarFreq s) :
    ∃ p : Phase, sparse s p ∧
      ∀ u : Option (Fin s) → ℤ,
        weightedScore (varAverage (varFrozen a) (varVector b f) u) ≤ B b p := by
  let T := varAmplitudeBox (fun i => ‖a i‖)
  have hT : IsCompact T := varAmplitudeBox_compact _
  have ha : a ∈ T := varAmplitudeBox_mem.2 (fun _ => le_rfl)
  obtain ⟨c,hc,hmax⟩ := hT.exists_isMaxOn ⟨a,ha⟩ (varArray_score_continuous b f).continuousOn
  refine ⟨varArray f c,varArray_sparse f c,fun u => ?_⟩
  apply varAverage_score_le (varFrozen_continuous a) (fun _ => (varFrozen_unit a _).le)
  intro y
  let v := fun i => (u i:ℝ)*y
  have he : (fun x => varOffset (varFrozen a) (varVector b f) u x y) =
      (fun x => wave 1 (v none) * varCarrier b (varArray f (varRotate a v)) x) :=
    funext (varFrozen_offset_eq a v b f)
  rw [he,show weightedScore (fun x => wave 1 (v none) * varCarrier b (varArray f (varRotate a v)) x) =
      B b (varArray f (varRotate a v)) from unit_multiplier_score _ _ (wave_real (v none) 1)]
  apply hmax
  apply varAmplitudeBox_mem.2
  intro i
  simp [varRotate,wave_real]

theorem varBounded_attains {s : ℕ} (f : ℕ → VarFreq s)
    (a : ℕ → Fin s → ℂ) (b : ℕ → ℤ)
    (hbound : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ i, ‖a n i‖ ≤ M)
    (hscore : Tendsto (fun n => B (b n) (varArray (f n) (a n))) atTop (𝓝 (Zsharp s))) :
    ∃ (b₀ : ℤ) (p : Phase), sparse s p ∧ B b₀ p = Zsharp s := by
  obtain ⟨M,hm⟩ := hbound
  have hs : ∃ᶠ n in atTop, a n ∈ varAmplitudeBox (fun _ => M) :=
    (hm.mono (fun n hn => varAmplitudeBox_mem.2 hn)).frequently
  obtain ⟨c,_,φ,hφ,hc⟩ := (varAmplitudeBox_compact (fun _ : Fin s => M)).tendsto_subseq' hs
  obtain ⟨ψ,hψ,hEsc⟩ := var_discrete_subseq
    (fun n k => varDot k (varVector (b (φ n)) (f (φ n))))
  let ix := φ ∘ ψ
  let r := fun n => varVector (b (ix n)) (f (ix n))
  have hix : Tendsto ix atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hc' : Tendsto (fun n => a (ix n)) atTop (𝓝 c) := hc.comp hψ.tendsto_atTop
  obtain ⟨n₀,hr⟩ := var_stable_reference r
  obtain ⟨p,hp,hpmax⟩ := varFrozen_avg_max c (b (ix n₀)) (f (ix n₀))
  have hOld : Tendsto (fun n => B (b (ix n)) (varArray (f (ix n)) (a (ix n))))
      atTop (𝓝 (Zsharp s)) := hscore.comp hix
  have hwin : Tendsto (fun n => KAM.III.Profile.mass *
      ∑ i, (‖a (ix n) i-c i‖+‖a (ix n) i-c i‖)) atTop (𝓝 0) := by
    simpa [Function.comp_def] using ((varAmplitude_distance_continuous c).continuousAt.tendsto).comp hc'
  have hdiff : Tendsto (fun n => B (b (ix n)) (varArray (f (ix n)) c) -
      B (b (ix n)) (varArray (f (ix n)) (a (ix n)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [(tendsto_order.1 hwin).2 ε hε] with n hn
    rw [Real.dist_eq,sub_zero]
    exact (varArray_score_diff (f (ix n)) c (a (ix n)) (b (ix n))).trans_lt
      (by simpa only [norm_sub_rev] using hn)
  have hnew : Tendsto (fun n => weightedScore (varTrace (varFrozen c) (r n)))
      atTop (𝓝 (Zsharp s)) := by
    have ht := hdiff.add hOld
    simp only [sub_add_cancel,zero_add] at ht
    simpa only [r,varFrozen_trace_eq,varCarrier_score] using ht
  have hD := varScore_tendsto_diff
    (f:=fun n => varTrace (varFrozen c) (r n))
    (g:=fun n => varAverage (varFrozen c) (r n₀) (r n-r n₀))
    (fun n x => varFrozen_unit c _ |>.le)
    (fun n x => varAverage_unit (fun y => (varFrozen_unit c y).le) (r n₀) (r n-r n₀) x)
    (fun j => varAverage_coeff_tendsto (varFrozen_continuous c) (varFrozen_approx c)
      r n₀ hr (fun k => hEsc k) j)
  have havg : Tendsto (fun n => weightedScore (varAverage (varFrozen c) (r n₀) (r n-r n₀)))
      atTop (𝓝 (Zsharp s)) := by
    have ht := hnew.sub hD
    simpa only [sub_sub_cancel,sub_zero] using ht
  refine ⟨b (ix n₀),p,hp,le_antisymm (B_le_Zsharp hp _) ?_⟩
  exact le_of_tendsto' havg (fun n => hpmax (r n-r n₀))

end KAM.Supplement
