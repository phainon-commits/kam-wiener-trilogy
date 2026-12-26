import KAM.III.PairLoudIndexPower
import KAM.III.PairLoudFastInverseBudget

noncomputable section
namespace KAM.III.History.LoudPhase
open Loud Filter

namespace ProfileIndex
variable {ω A : ℝ} {hw : Irrational ω}

abbrev fast (i : ProfileIndex hw A) := fastChart i.p.tune.ratio i.p.tune.b i.p.tune.U

theorem slope_pos (i : ProfileIndex hw A) : 0 < i.p.tune.b :=
  (mul_pos loud_slope_constants.1 (Real.rpow_pos_of_pos
    (Nat.cast_pos.mpr ((blocks i.j).U_valid.1.trans_le (blocks i.j).U_valid.2)) _)).trans_le i.lift.slopeLower

theorem eta_small (hA : 1 ≤ A) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ProfileIndex hw A in scales hw A, i.p.eta ≤ ε :=
  ((eta_power hA).eventually_small grow (by norm_num) hε).mono
    fun _ hi => (le_abs_self _).trans hi

private def HasFastInverse (i : ProfileIndex hw A) :=
  ∃ e : ℝ → ℝ, ∀ x, e x+i.fast (e x)=x

def fastInv (i : ProfileIndex hw A) : ℝ → ℝ := by
  classical
  exact if q : HasFastInverse i then Classical.choose q else id

theorem fastInv_eq (i : ProfileIndex hw A) {e : ℝ → ℝ} (he : ∀ x, e x+i.fast (e x)=x)
    (hsmall : ∀ x, |deriv i.fast x| ≤ 1/2) : i.fastInv=e := by
  have hExists : HasFastInverse i := ⟨e,he⟩
  have H (x : ℝ) : HasDerivAt (fun x => x+i.fast x) (1+deriv i.fast x) x := by
    have hf : Differentiable ℝ i.fast := (fastChart_contDiff (n:=1) i.p.tune.Ratiopos
      i.p.tune.Ratiosmall).differentiable (by norm_num)
    simpa only [Pi.add_def,id_eq] using! (hasDerivAt_id x).add (hf x).hasDerivAt
  have hMono : StrictMono (fun x => x+i.fast x) :=
    strictMono_of_deriv_pos fun x => by
      rw [(H x).deriv]
      linarith only [(abs_le.mp (hsmall x)).1]
  funext x
  unfold fastInv
  rw [dif_pos hExists]
  exact hMono.injective ((Classical.choose_spec hExists x).trans (he x).symm)

theorem fastJets (hA : 1 ≤ A) :
    Jets (fun i : ProfileIndex hw A => i.fast) (-0.018) ∧
    Jets (fun (i : ProfileIndex hw A) x => i.fastInv x-x) (-0.018) ∧
    Jets (fun (i : ProfileIndex hw A) x => deriv i.fast (i.fastInv x)) (-0.018) := by
  have detailed (n : ℕ) : ∃ B : ℝ, 0 < B ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      IteratedBudget n (B*i.p.eta) i.fast ∧
      IteratedBudget n (B*i.p.eta) (fun x => i.fastInv x-x) ∧
      IteratedBudget n (B*i.p.eta) (fun x => deriv i.fast (i.fastInv x)) := by
    obtain ⟨B,ε,hB,hε,h⟩ := fastProfile_uniform (n+1)
    obtain ⟨D,hD,hder⟩ := fastChart_deriv_bound
    refine ⟨B,hB,?_⟩
    filter_upwards [eta_small (hw:=hw) hA hε,eta_small (hw:=hw) hA (show 0 < 1 from zero_lt_one),
      eta_small (hw:=hw) hA (show 0 < 1/(2*D) by positivity)] with i hE hE' hD'
    obtain ⟨e,he,_,hf,hI,hQ⟩ := h i.p.tune.Ratiopos i.p.tune.Ratiosmall i.slope_pos i.p.tune.Upos hE
    have hEq := i.fastInv_eq he (fun x => (hder i.p.tune.Ratiopos i.p.tune.Ratiosmall
      i.slope_pos i.p.tune.Upos hE' x).trans (by
        have H := (le_div_iff₀ (by positivity : 0 < 2*D)).mp hD'
        change D*i.p.eta ≤ 1/2
        linarith only [H]))
    rw [hEq]
    exact ⟨⟨hf.1.of_le (by exact_mod_cast (show n≤n+1+1 by omega)),
      fun j hj x => hf.2 j (by omega) x⟩,
      ⟨hI.1.of_le (by exact_mod_cast Nat.le_succ n),fun j hj x => hI.2 j (by omega) x⟩,
      ⟨hQ.1.of_le (by exact_mod_cast Nat.le_succ n),fun j hj x => hQ.2 j (by omega) x⟩⟩
  obtain ⟨D,hD,hE⟩ := eta_power (hw:=hw) hA
  have res (n : ℕ) : ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ i : ProfileIndex hw A in scales hw A,
      IteratedBudget n (B*i.u^(-0.018:ℝ)) i.fast ∧
      IteratedBudget n (B*i.u^(-0.018:ℝ)) (fun x => i.fastInv x-x) ∧
      IteratedBudget n (B*i.u^(-0.018:ℝ)) (fun x => deriv i.fast (i.fastInv x)) := by
    obtain ⟨B,hB,h⟩ := detailed n
    refine ⟨B*D,mul_nonneg hB.le hD,?_⟩
    filter_upwards [h,hE] with i h hE
    have H : B*i.p.eta ≤ B*D*i.u^(-0.018:ℝ) := calc
      _ ≤ B*(D*i.u^(-0.018:ℝ)) := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hE) hB.le
      _ = _ := by ring
    exact ⟨h.1.mono H,h.2.1.mono H,h.2.2.mono H⟩
  exact ⟨fun n => let ⟨B,hB,h⟩ := res n; ⟨B,hB,h.mono fun _ hi => hi.1⟩,
    fun n => let ⟨B,hB,h⟩ := res n; ⟨B,hB,h.mono fun _ hi => hi.2.1⟩,
    fun n => let ⟨B,hB,h⟩ := res n; ⟨B,hB,h.mono fun _ hi => hi.2.2⟩⟩

end ProfileIndex
end KAM.III.History.LoudPhase
