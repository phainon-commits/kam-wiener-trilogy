import KAM.III.SignedPhysicalTaylor
import KAM.III.LedgerSignedDrift
import KAM.III.SignedComponent

noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Wiener Set

theorem physicalSlope_hasDeriv {ω ρ : ℝ} {F u : Strip.Seq} (h : Solution ω ρ F u)
    (hρ : 0 < ρ) (x : ℝ) :
    HasDerivAt (physicalSlope u) (physicalSlope u x*logCurvature u x) x := by
  have hd := (h.deriv.hasDeriv (z := (x:ℂ)) (by simpa using hρ)).comp_ofReal
  have HH : HasDerivAt (physicalSlope u) (slopeDerivative u x) x :=
    ((Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hd).const_add 1)
  have hp : physicalSlope u x ≠ 0 := by linarith [physicalSlope_ge h hρ.le x]
  have he : physicalSlope u x*logCurvature u x=slopeDerivative u x := by
    unfold logCurvature
    field_simp [hp]
  rwa [he]

theorem physicalSlope_le_two {ω ρ : ℝ} {F u : Strip.Seq} (h : Solution ω ρ F u)
    (hρ : 0 ≤ ρ) (x : ℝ) : physicalSlope u x ≤ 2 := by
  have hh := (Complex.abs_re_le_norm (eval (D u) x)).trans
    ((h.deriv.eval_bound (z := (x:ℂ)) (by simpa using hρ)).trans h.small)
  unfold physicalSlope
  linarith [(abs_le.mp hh).2]

theorem chordLog_approx {ω ρ δ K : ℝ} {F u : Strip.Seq} (h : Solution ω ρ F u)
    (hρ : 0 < ρ) (hδ : 0 < δ)
    (hK : ∀ x y, |logCurvature u x-logCurvature u y| ≤ K*|x-y|) (x : ℝ) :
    |chordLog u δ x-logCurvature u x| ≤ K*δ := by
  have hK' : 0 ≤ K := by
    have H := hK (x+1) x
    rw [add_sub_cancel_left,abs_one,mul_one] at H
    exact (abs_nonneg _).trans H
  let g := fun t => logSlope u t-logCurvature u x*(t-x)
  have hg (t : ℝ) : HasDerivAt g (logCurvature u t-logCurvature u x) t := by
    have H := (logSlope_hasDeriv h hρ t).sub (((hasDerivAt_id t).sub_const x).const_mul (logCurvature u x))
    change HasDerivAt g (logCurvature u t-logCurvature u x*1) t at H
    simpa only [mul_one] using H
  have H := signed_chord_mv (E := K*δ) hδ (fun t _ => hg t) (x := x)
    (fun t ht => by
      exact (hK t x).trans (mul_le_mul_of_nonneg_left (by
        rw [abs_of_nonneg (sub_nonneg.mpr ht.1)]
        linarith [ht.2]) hK'))
  have he : chordLog u δ x-logCurvature u x=(g (x+δ)-g x)/δ := by
    dsimp [chordLog,g]
    field_simp [hδ.ne']
    ring
  rwa [← he] at H

theorem signed_physical_proxy {ω C : ℝ} {hw : Irrational ω} (h : SparsePairs hw)
    (reg : Shell.Regime ω 2 1 C r) (j : ℕ) (z : Ledger.Point) (hz : Ledger.Domain z)
    {f : X} (hf : ‖f‖ ≤ Shell.small 2 C r) (hf₁ : ‖f‖ ≤ 1)
    {a b M δ B θ ζ Λ : ℝ} (hΛ : 0 < Λ) (hδ : 0 < δ) (hζ : ζ ≤ z.massExp)
    (hM : 2 ≤ M) (he : Real.exp 1 ≤ M)
    (hM₀ : curvatureCost₀ ≤ M) (hM₁ : curvatureCost₁ ≤ M)
    (hBig : 128*M^10 ≤ (h.P (j+1):ℝ)^(0.0001:ℝ))
    (hδmax : δ ≤ M*(h.P (j+1):ℝ)^(z.mu/100000-0.5))
    (hB : (h.P (j+1):ℝ)^z.sExp/M ≤ |B|) (hB' : |B| ≤ M*(h.P (j+1):ℝ)^z.sExp)
    (hθ : (h.P (j+1):ℝ)^(-z.widthExp-ζ)/M ≤ |θ|)
    (hcoarse :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b, ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), |logCurvature u y-B| ≤ |B|/2)
    (hδb :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b, |signedDifference θ (chordLog u δ) x| ≤ M*(h.P (j+1):ℝ)^(-z.betaExp))
    (hδdb :
      let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
      ∀ x ∈ Icc a b,
        |signedDifference θ (chordCurvature u δ) x| ≤ M*(h.P (j+1):ℝ)^(z.derivativeExp ζ)) :
    let u := axisPrefix ω f ⌊(h.P (j+1):ℝ)^(0.49999:ℝ)⌋₊
    let G := signedProxy Λ δ B θ (physicalSlope u) (chordLog u δ)
    let scale := Λ*(|B|^3*|θ|)
    let V := Real.exp (-1)*(1/16)*scale
    let W := (4*Real.exp 1*M+Real.exp (-1)*(1/16))*scale
    (∀ x ∈ Icc a b, HasDerivAt G (deriv G x) x) ∧
      ((∀ x ∈ Icc a b, V ≤ deriv G x ∧ deriv G x ≤ W) ∨
        (∀ x ∈ Icc a b, -W ≤ deriv G x ∧ deriv G x ≤ -V)) := by
  let P := (h.P (j+1):ℝ)
  let N := ⌊P^(0.49999:ℝ)⌋₊
  let u := axisPrefix ω f N
  let c := logCurvature u
  let b₀ := chordLog u δ
  let b₁ := chordCurvature u δ
  let G := signedProxy Λ δ B θ (physicalSlope u) b₀
  have hP : 1 ≤ P := Nat.one_le_cast.mpr (SparsePairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hP
  have hM' : 0 < M := by linarith
  have hN : 0 < N := Nat.floor_pos.mpr (Real.one_le_rpow hP (by norm_num))
  have hN' : (N:ℝ) ≤ P^(0.49999:ℝ) := Nat.floor_le (pow_pos_of_large hP _).le
  have hU := Relative.prefix_solution reg hw hf hN
  change Solution ω ((1/32:ℝ)/N) _ u at hU
  have hρ : 0 < (1/32:ℝ)/N := by positivity
  have hB₀ : B ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hB)
  have hθ₀ : θ ≠ 0 := abs_pos.mp ((div_pos (pow_pos_of_large hP _) hM').trans_le hθ)
  have hK := (signed_curvature_lipschitz h reg j hf hf₁ hN hN').1
  have hK' (x y : ℝ) : |c x-c y| ≤ M*P^(0.14:ℝ)*|x-y| := by
    exact (hK x y).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hM₁ (pow_pos_of_large hP _).le) (abs_nonneg _))
  have hcb (x : ℝ) : |c x-b₀ x| ≤ M^2*P^(z.mu/100000-0.36) := by
    rw [abs_sub_comm (c x) (b₀ x)]
    change |chordLog u δ x-logCurvature u x| ≤ _
    refine (chordLog_approx hU hρ hδ hK' x).trans ?_
    calc
      _ ≤ (M*P^(0.14:ℝ))*(M*P^(z.mu/100000-0.5)) :=
        mul_le_mul_of_nonneg_left hδmax (by positivity)
      _ = M^2*P^(z.mu/100000-0.36) := by
        rw [show (M*P^(0.14:ℝ))*(M*P^(z.mu/100000-0.5)) =
            M^2*(P^(0.14:ℝ)*P^(z.mu/100000-0.5)) by ring,← Real.rpow_add hp]
        congr 1
        ring
  have hDb (x : ℝ) : |b₁ x| ≤ M*P^(0.14:ℝ) := by
    unfold b₁ chordCurvature
    rw [abs_div,abs_of_pos hδ,div_le_iff₀ hδ]
    have H := hK' (x+δ) x
    rwa [add_sub_cancel_left,abs_of_pos hδ] at H
  have hcNorm (x : ℝ) : |c x| ≤ M*P^(0.0484:ℝ) := by
    have H := (signed_curvature_bounds h reg j hf hf₁ hN hN' x).1
    rw [physicalCurvatureJet_zero hU.deriv hρ.le] at H
    exact H.trans (mul_le_mul_of_nonneg_right hM₀ (pow_pos_of_large hP _).le)
  have hbNorm (x : ℝ) : |b₀ x| ≤ M*P^(0.0484:ℝ) := by
    exact signed_chord_mv hδ (fun y _ => logSlope_hasDeriv hU hρ y) (fun y _ => hcNorm y)
  have hnorm {e : ℝ} (hs : e+z.mu/100000-0.5 ≤ -(0.0001:ℝ))
      {v : ℝ} (hv : |v| ≤ M*P^e) : |δ*v| ≤ 1 := by
    have hMpow : M^2 ≤ P^(0.0001:ℝ) :=
      (pow_le_pow_right₀ (by linarith : 1 ≤ M) (by norm_num : (2:ℕ) ≤ 10)).trans
        ((le_mul_of_one_le_left (pow_nonneg hM'.le 10) (by norm_num : (1:ℝ) ≤ 128)).trans hBig)
    rw [abs_mul,abs_of_pos hδ]
    refine (mul_le_mul hδmax hv (abs_nonneg _) (by positivity)).trans ?_
    rw [show (M*P^(z.mu/100000-0.5))*(M*P^e) =
      M^2*(P^(z.mu/100000-0.5)*P^e) by ring,← Real.rpow_add hp]
    refine (mul_le_mul hMpow (pow_order hP (show z.mu/100000-0.5+e ≤ -(0.0001:ℝ) by linarith only [hs])) (by positivity)
      (pow_pos_of_large hP _).le).trans_eq ?_
    rw [← Real.rpow_add hp,show (0.0001:ℝ)+(-0.0001)=0 by norm_num,Real.rpow_zero]
  have hmu := (Ledger.all_bounds hz).mu.2
  have hBn : |δ*B| ≤ 1 := hnorm (by linarith [((ledger_s_bounds hz).2)]) hB'
  have hbn (x : ℝ) : |δ*b₀ x| ≤ 1 := hnorm (by linarith) (hbNorm x)
  have pointwise (x : ℝ) (hx : x ∈ Icc a b) :
      ∃ D, HasDerivAt G D x ∧
        if 0 < B^3*θ then
          Λ*(Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) ≤ D ∧
            D ≤ Λ*(4*Real.exp 1*M+Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|)
        else
          -Λ*(4*Real.exp 1*M+Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) ≤ D ∧
            D ≤ -Λ*(Real.exp (-1)*((1/2:ℝ)/8))*(|B|^3*|θ|) := by
    let Ec := M*P^(-z.betaExp)+2*M^2*P^(z.mu/100000-0.36)
    have hEc : |signedDifference θ c x| ≤ Ec := by
      have H := abs_add_le (signedDifference θ b₀ x)
        ((c (x+θ)-b₀ (x+θ))-(c x-b₀ x))
      have he : signedDifference θ b₀ x+
          ((c (x+θ)-b₀ (x+θ))-(c x-b₀ x))=signedDifference θ c x := by unfold signedDifference; ring
      rw [he] at H
      exact H.trans ((add_le_add (hδb x hx) ((abs_sub _ _).trans
        (add_le_add (hcb (x+θ)) (hcb x)))).trans_eq (by dsimp [Ec]; ring))
    have herr := proxy_drift_budget hz hζ hP (by linarith) he hBig hB hB' hθ hδ.le hδmax
      (Ec := Ec) (Eb := M*P^(-z.betaExp)) (Ed := M*P^(z.derivativeExp ζ)) (Db := M*P^(0.14:ℝ))
      le_rfl (by positivity) le_rfl le_rfl (by positivity) le_rfl
    exact signed_proxy_drift_at hδ hΛ hB₀ hθ₀ (by norm_num)
      (physicalSlope_hasDeriv hU hρ) (chordLog_hasDeriv hU hρ δ)
      (fun y hy => ⟨⟨physicalSlope_ge hU hρ.le y,(physicalSlope_le_two hU hρ.le y).trans hM⟩,
        hcoarse x hx y hy⟩)
      hBn (hbn x) (hbn (x+θ)) hEc (hδb x hx) (hδdb x hx) (hDb x) herr
  refine ⟨fun x hx => ?_,?_⟩
  · obtain ⟨D,hD,_⟩ := pointwise x hx
    exact hD.deriv ▸ hD
  · by_cases hp : 0 < B^3*θ
    · left
      intro x hx
      obtain ⟨D,hD,hBD⟩ := pointwise x hx
      rw [if_pos hp] at hBD
      change _ ≤ deriv G x ∧ deriv G x ≤ _
      rw [hD.deriv]
      constructor <;> nlinarith only [hBD.1,hBD.2]
    · right
      intro x hx
      obtain ⟨D,hD,hBD⟩ := pointwise x hx
      rw [if_neg hp] at hBD
      change _ ≤ deriv G x ∧ deriv G x ≤ _
      rw [hD.deriv]
      constructor <;> nlinarith only [hBD.1,hBD.2]

end KAM.III
