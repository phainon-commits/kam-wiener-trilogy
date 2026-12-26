import KAM.I.FormalForce

namespace KAM.I.Coeff.Laurent

theorem mean_one_value (K : Type*) [CommRing K] : mean (1 : Modes K) = 1 := by
  rw [← map_one (algebraMap K (Modes K)), scalar_single]
  simp

structure FormalSolution (z : ℂˣ) (a : ℂ) (n : ℕ) (k : Fin n → ℤ) where
  u : Modes (Jet ℂ n)
  body_zero : body n u = 0
  mean_zero : mean u = 0
  nilpotent_order : u^(n+1) = 0
  exact_equation : (scalarCharacter z n).delta u = forceCompose n k a (n+1) u

theorem body_mean (n : ℕ) (f : Modes (Jet ℂ n)) :
    bodyScalar n (mean f) = mean (body n f) := by simp

theorem body_liftLabel (n : ℕ) (f : Modes (Jet ℂ n)) :
    body (n+1) (scalarMap (liftLabel n) f) = body n f := by
  apply AddMonoidAlgebra.coeff_injective
  ext j
  simp

theorem mean_liftLabel (n : ℕ) (f : Modes (Jet ℂ n)) :
    mean (scalarMap (liftLabel n) f) = liftLabel n (mean f) := by simp

theorem slope_inverse_witnesses (z : Character (Jet ℂ n)) (h : Modes (Jet ℂ n))
    (hh : body n h=1) :
    ∃ (hi AI : Modes (Jet ℂ n)) (MI : Jet ℂ n),
      hi*h=1 ∧ (h*z.shift h)*AI=1 ∧ MI*mean AI=1 := by
  have hAb : body n (h*z.shift h)=1 := by
    rw [map_mul, scalarMap_shift, hh, Character.shift_one, mul_one]
  obtain ⟨hi,hhi⟩ := (isUnit_body_one n h hh).exists_left_inv
  obtain ⟨AI,hAI⟩ := (isUnit_body_one n (h*z.shift h) hAb).exists_right_inv
  have hAIb : body n AI=1 := by
    have hAI' := congrArg (body n) hAI
    simpa only [map_mul, hAb, one_mul, map_one] using hAI'
  have hAIm : bodyScalar n (mean AI)=1 := by
    rw [body_mean, hAIb, mean_one_value]
  have hiMAI : IsUnit (mean AI) := by
    apply (isUnit_iff_constantPart n _).mpr
    rw [← bodyScalar_apply, hAIm]
    exact isUnit_one
  obtain ⟨MI,hMI⟩ := hiMAI.exists_left_inv
  exact ⟨hi, AI, MI, hhi, hAI, hMI⟩


theorem FormalSolution.adjoin_marked {n : ℕ} {z : ℂˣ} {a : ℂ}
    (hrot : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1) (ha : a ≠ 0)
    (k : Fin (n+1) → ℤ) (hnew : k (Fin.last n) ≠ 0)
    (old : FormalSolution z a n (fun i => k i.castSucc)) :
    let m := n+1
    let u := scalarMap (liftLabel n) old.u
    let h := 1+derivative (embedScalar m a) u
    let l := k (Fin.last n)
    let g := AddMonoidAlgebra.single l 1 *
      jetExp (expCoefficients (embedScalar m) (a*(l : ℂ))) m u
    ∃ (w : FormalSolution z a m k) (AI : Modes (Jet ℂ m)) (mAI : Jet ℂ m),
      (h*(scalarCharacter z m).shift h)*AI=1 ∧ mAI*mean AI=1 ∧
      w.u = u + label m (Fin.last n) • markedSolution AI mAI
        (fun i : ℤ => embedScalar m ((((z^i : ℂˣ) : ℂ)-1)⁻¹))
        (fun i : ℤ => embedScalar m ((1-((z^(-i) : ℂˣ) : ℂ))⁻¹)) h g := by
  let m := n+1
  let zₘ := scalarCharacter z m
  let φ : ℂ →+* Jet ℂ m := embedScalar m
  let u : Modes (Jet ℂ m) := scalarMap (liftLabel n) old.u
  have hu : u^m=0 := by
    dsimp only [u,m]
    rw [← map_pow, old.nilpotent_order, map_zero]
  have hub : body m u=0 := (body_liftLabel n old.u).trans old.body_zero
  have hum : mean u=0 := by
    dsimp only [u]
    rw [mean_liftLabel, old.mean_zero, map_zero]
  let e := fun i : Fin n => wave m k i.castSucc
  let la := fun i : Fin n => a*(k i.castSucc : ℂ)
  let c := fun i => expCoefficients φ (la i)
  let μ := fun i => φ (la i)
  have he (i : Fin n) : derivative (φ a) (e i) = algebraMap (Jet ℂ m) _ (μ i)*e i :=
    wave_eigen m k i.castSucc a
  have hc (i : Fin n) (j : ℕ) : c i (j+1)*(j+1 : Jet ℂ m)=μ i*c i j :=
    expCoefficients_recurrence φ _ j
  have hEq : zₘ.delta u = compose (Fin n) e c m u := by
    have h := congrArg (scalarMap (liftLabel n)) old.exact_equation
    rw [liftLabel_delta, liftLabel_forceCompose] at h
    exact h
  let h := 1+derivative (φ a) u
  let p := potential (Fin n) e c μ m u
  have hk : zₘ.delta h = p*h := slope_kernel zₘ _ e c μ he hc m u hu hEq
  have hh : mean h=1 := by
    change mean (1+derivative (φ a) u)=1
    rw [map_add, mean_derivative, add_zero, mean_one_value]
  have hhb : body m h=1 := by
    change body m (1+derivative (φ a) u)=1
    rw [map_add, map_one, scalarMap_derivative, hub, map_zero, add_zero]
  obtain ⟨hi,AI,mAI,hhi,hAI,hmAI⟩ := slope_inverse_witnesses zₘ h hhb
  let l := k (Fin.last n)
  let ef := AddMonoidAlgebra.single l (1 : Jet ℂ m)
  let lamF := a*(l : ℂ)
  let cf := expCoefficients φ lamF
  let ν := φ lamF⁻¹
  have hlamF : lamF ≠ 0 := mul_ne_zero ha (by exact_mod_cast hnew)
  have hν : ν*(φ a*(l : Jet ℂ m))=1 := by
    change φ lamF⁻¹ * (φ a*(l : Jet ℂ m))=1
    rw [← map_intCast φ l, ← map_mul]
    change φ lamF⁻¹ * φ lamF = 1
    rw [← map_mul, inv_mul_cancel₀ hlamF, map_one]
  have hcf : ∀ j, cf (j+1)*(j+1 : Jet ℂ m)=φ lamF*cf j := expCoefficients_recurrence φ lamF
  have hcf' : ∀ j, cf (j+1)*(j+1 : Jet ℂ m)=(φ a*(l : Jet ℂ m))*cf j := by
    intro j
    rw [← map_intCast φ l, ← map_mul]
    exact hcf j
  let g := ef*jetExp cf m u
  have hg : mean (h*g)=0 :=
    marked_source_has_mean_zero (φ a) u l 1 cf ν m hu hν hcf'

  let bP := fun i : ℤ => φ ((((z^i : ℂˣ) : ℂ)-1)⁻¹)
  let bM := fun i : ℤ => φ ((1-((z^(-i) : ℂˣ) : ℂ))⁻¹)
  let v := markedSolution AI mAI bP bM h g
  have hv := markedSolution_spec zₘ bP bM (unit_forward_inverse φ z hrot)
    (unit_backward_inverse φ z hrot) h hi p AI g mAI hhi hh hAI hmAI hk hg
  let t := label m (Fin.last n)
  have ht : t*t=0 := label_last_sq n
  have htn : algebraMap (Jet ℂ m) (Modes (Jet ℂ m)) t *
      algebraMap (Jet ℂ m) (Modes (Jet ℂ m)) t = 0 := by
    rw [← map_mul, ht, map_zero]
  let w := u+t • v
  have wb : body m w=0 := by
    change body m (u+t • v)=0
    rw [Algebra.smul_def, map_add, hub, map_mul, scalar_single, scalarMap_single]
    rw [label_body]
    simp
  have wm : mean w=0 := by
    change mean (u+t • v)=0
    rw [map_add, map_smul, hum, show mean v=0 from hv.1, smul_zero, add_zero]
  have wn : w^(m+1)=0 := by
    change (u+t • v)^(m+1)=0
    rw [Algebra.smul_def, marked_pow u _ v htn, pow_succ u m, Nat.succ_sub_one, hu]
    simp
  have hEq' : zₘ.delta u = compose (Fin n) e c (m+1) u := by
    rw [hEq]
    simp only [compose, jetExp_stable _ m u hu]
  have sol := extend_exact zₘ e c μ hc ef cf (φ lamF) t hcf ht m u v hu hEq' hv.2
  have hexact : zₘ.delta w = forceCompose (n+1) k a (m+1) w := by
    rw [forceCompose_last, sol]
    rfl
  exact ⟨⟨w,wb,wm,wn,hexact⟩,AI,mAI,hAI,hmAI,rfl⟩

theorem FormalSolution.adjoin {n : ℕ} {z : ℂˣ} {a : ℂ}
    (hrot : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1) (ha : a ≠ 0)
    (k : Fin (n+1) → ℤ) (hnew : k (Fin.last n) ≠ 0)
    (old : FormalSolution z a n (fun i => k i.castSucc)) :
    Nonempty (FormalSolution z a (n+1) k) := by
  obtain ⟨w,_,_,_,_,_⟩ := old.adjoin_marked hrot ha k hnew
  exact ⟨w⟩
/-- The normalized formal response exists at each finite family of
independent Fourier labels, with no quantitative small-divisor bound. -/
theorem formal_solution_exists (z : ℂˣ) (a : ℂ)
    (hrot : ∀ i : ℤ, i ≠ 0 → (↑(z^i) : ℂ) ≠ 1) (ha : a ≠ 0) :
    ∀ n (k : Fin n → ℤ), (∀ i, k i ≠ 0) → Nonempty (FormalSolution z a n k) := by
  intro n
  induction n with
  | zero =>
    intro k _
    refine ⟨⟨0, map_zero _, map_zero _, by simp, ?_⟩⟩
    simp [forceCompose, compose]
  | succ n ih =>
    intro k hk
    obtain ⟨u⟩ := ih (fun i => k i.castSucc) (fun i => hk i.castSucc)
    exact u.adjoin hrot ha k (hk (Fin.last n))

end KAM.I.Coeff.Laurent

