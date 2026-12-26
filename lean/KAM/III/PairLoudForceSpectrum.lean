import KAM.III.PairLoudInverseBoth
import KAM.III.PairLoudVectorPower
import KAM.III.PairLoudPackForce

noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip Filter

/-- Fourier data for a real function, before proving that its mean vanishes. -/
structure RealSpectrum (r M : ℝ) (f : ℝ → ℝ) where
  seq : Seq
  mem : Wiener.Mem (Wiener.weight r) seq
  norm : Wiener.size (Wiener.weight r) seq ≤ M
  eval : ∀ x : ℝ, Strip.eval seq x=(f x:ℂ)

theorem RealSpectrum.mem_zero {r M : ℝ} {f : ℝ → ℝ}
    (h : RealSpectrum r M f) (hr : 0 ≤ r) : Strip.Mem 0 h.seq := by
  unfold Strip.Mem Strip.mass
  apply h.mem.of_nonneg_of_le (fun x => mul_nonneg (Strip.weight_pos 0 x).le (norm_nonneg _))
  intro k
  rw [Strip.weight_real,one_mul]
  exact le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one hr k)

def RealSpectrum.add {r A B : ℝ} {f g : ℝ → ℝ}
    (hf : RealSpectrum r A f) (hg : RealSpectrum r B g) (hr : 0 ≤ r) :
    RealSpectrum r (A+B) (f+g) where
  seq := hf.seq+hg.seq
  mem := (hf.mem.add hg.mem).of_nonneg_of_le
    (fun i => mul_nonneg (Wiener.weight_pos r i).le (norm_nonneg _))
    (fun i => by
      simp only [Pi.add_apply,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Wiener.weight_pos r i).le)
  norm := by
    unfold Wiener.size
    have h₁ : ∀ i, Wiener.weight r i*‖(hf.seq+hg.seq) i‖ ≤
        Wiener.weight r i*‖hf.seq i‖+Wiener.weight r i*‖hg.seq i‖ := by
      intro i
      simp only [Pi.add_apply,← mul_add]
      exact mul_le_mul_of_nonneg_left (norm_add_le ..) (Wiener.weight_pos r i).le
    have h₂ := ((hf.mem.add hg.mem).of_nonneg_of_le
      (fun i => mul_nonneg (Wiener.weight_pos r i).le (norm_nonneg _)) h₁).tsum_le_tsum h₁
      (hf.mem.add hg.mem)
    rw [hf.mem.tsum_add hg.mem] at h₂
    exact h₂.trans (add_le_add hf.norm hg.norm)
  eval x := by
    rw [(hf.mem_zero hr).eval_add (hg.mem_zero hr) (by simp),hf.eval,hg.eval]
    simp only [Pi.add_apply, Complex.ofReal_add]

def traceProfile {d : ℕ} (ν : Fin d → ℤ) {F : Type*} (g : (Fin d → ℝ) → F) (x : ℝ) :=
  g (fun i => (ν i:ℝ)*x)

def LatticePeriodic {d : ℕ} {F : Type*} (g : (Fin d → ℝ) → F) : Prop :=
  ∀ x (k : Fin d → ℤ), g (x+(fun i => (k i:ℝ)))=g x

theorem LatticePeriodic.trace {d : ℕ} {ν : Fin d → ℤ} {g : (Fin d → ℝ) → ℝ}
    (hg : LatticePeriodic g) : Function.Periodic (traceProfile ν g) 1 := by
  intro x
  unfold traceProfile
  rw [show (fun i => (ν i:ℝ)*(x+1))=(fun i => (ν i:ℝ)*x)+(fun i => (ν i:ℝ)) by funext i; simp [mul_add]]
  exact hg _ _

theorem LatticePeriodic.add {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : LatticePeriodic f) (hg : LatticePeriodic g) : LatticePeriodic (f+g) := by
  intro x k
  exact congrArg₂ (·+·) (hf x k) (hg x k)

theorem LatticePeriodic.sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : LatticePeriodic f) (hg : LatticePeriodic g) : LatticePeriodic (f-g) := by
  intro x k
  exact congrArg₂ (·-·) (hf x k) (hg x k)

theorem LatticePeriodic.shift {d : ℕ} {f g : (Fin d → ℝ) → ℝ}
    (hf : LatticePeriodic f) (hg : LatticePeriodic g) (ν w : Fin d → ℝ) :
    LatticePeriodic (fun x => f (x+w+g x • ν)) := by
  intro x k
  change f (x+(fun i => (k i:ℝ))+w+g (x+(fun i => (k i:ℝ))) • ν) = f (x+w+g x • ν)
  rw [hg x k]
  have hE : x+(fun i => (k i:ℝ))+w+g x • ν =
      x+w+g x • ν+(fun i => (k i:ℝ)) := by abel
  rw [hE,hf]

theorem LatticePeriodic.coord {d : ℕ} (j : Fin d) {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) :
    LatticePeriodic (fun (x : Fin d → ℝ) => f (x j)) := by
  intro x k
  simpa only [Pi.add_apply,mul_one] using hf.int_mul (k j) (x j)

theorem LatticePeriodic.const {d : ℕ} (c : ℝ) : LatticePeriodic (fun (_ : Fin d → ℝ) => c) :=
  fun _ _ => rfl

theorem ProfilePower.fourier_trace {ι : Type*} {l : Filter ι} {U : ι → ℝ} {d : ℕ}
    {f : ι → (Fin d → ℝ) → ℝ} {ν : ι → Fin d → ℤ} {r a b : ℝ}
    (hU : ∀ᶠ i in l, 1 ≤ U i) (hr : 0 ≤ r) (hr' : r ≤ 6) (hb : 0 ≤ b)
    (hf : ProfilePower l U f a) (hper : ∀ᶠ i in l, LatticePeriodic (f i))
    (hν : ScalarPower l U (fun i => ‖fun k => (ν i k:ℝ)‖) b) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in l,
      Nonempty (RealSpectrum r (C*(U i)^(a+r*b)) (traceProfile (ν i) (f i))) := by
  obtain ⟨K,hK,hV⟩ := hν
  obtain ⟨B,hB,h⟩ := hf (8*d)
  let C := (1+K)^r*profileFourierConstant d r*B
  have hCF : 0 ≤ profileFourierConstant d r := by unfold profileFourierConstant; positivity
  refine ⟨C,by positivity,?_⟩
  filter_upwards [hU,hper,hV,h] with i hu hper hV hi
  let J := (1+K)*(U i)^b
  have hJ : 1 ≤ J := one_le_mul_of_one_le_of_one_le (by linarith only [hK]) (Real.one_le_rpow hu hb)
  have hA (k : Fin d) : |(ν i k:ℝ)| ≤ J := by
    have H := norm_le_pi_norm (fun k => (ν i k:ℝ)) k
    rw [Real.norm_eq_abs] at H
    refine (H.trans ((le_abs_self _).trans hV)).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hK]) (by positivity)
  obtain ⟨s,hm,hs,he⟩ := Fourier_profile_real hi hper (ν i) hr hr' hJ hA
  refine ⟨⟨s,hm,hs.trans_eq ?_,he⟩⟩
  have hu' := zero_lt_one.trans_le hu
  unfold C J
  rw [Real.mul_rpow (by positivity) (by positivity),← Real.rpow_mul hu'.le,mul_comm b r,
    Real.rpow_add hu']
  ring

end KAM.III.History.Loud
