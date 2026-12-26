import KAM.III.PairLoudPhaseScalar

noncomputable section
namespace KAM.III.History.Loud
open Filter

theorem ProfilePower.rmul {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} {f g : ι → E → ℝ} {a b : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i) (hf : ProfilePower l U f a) (hg : ProfilePower l U g b) :
    ProfilePower l U (fun i x => f i x*g i x) (a+b) := by
  simpa only [smul_eq_mul] using hf.smul hU hg

theorem ProfilePower.rpow_nat {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} {f : ι → E → ℝ} {a : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i) (hf : ProfilePower l U f a) (n : ℕ) :
    ProfilePower l U (fun i x => (f i x)^n) ((n:ℝ)*a) := by
  induction n with
  | zero => simpa only [pow_zero,Nat.cast_zero,zero_mul] using
      (ScalarPower.constant (l:=l) (U:=U) (1:ℝ)).const_profile (E:=E)
  | succ n ih =>
    have H := ih.rmul hU hf
    rw [Nat.cast_succ,add_mul,one_mul]
    simpa only [pow_succ] using H

theorem ProfilePower.scale {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {l : Filter ι} {U : ι → ℝ} {f : ι → E → ℝ} {a : ℝ} (hU : ∀ᶠ i in l, 0 < U i)
    (hf : ProfilePower l U f a) (k : ℝ) :
    ProfilePower l U (fun i x => k*f i x) a := by
  simpa only [zero_add,smul_eq_mul] using hf.const_smul hU (ScalarPower.constant (l:=l) (U:=U) k)

end KAM.III.History.Loud

namespace KAM.III.History.LoudPhase
open Loud Filter Set
namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def saving : ℝ := 0.000001

def tailClip (x : ℝ) := x*interior (-2) (-1) 1 2 x
def clippedTail (m : ℕ) (x : ℝ) := expTailMoment m 0 (tailClip x)

theorem clippedTail_eq (m : ℕ) {x : ℝ} (hx : |x| ≤ 1) : clippedTail m x=expTailMoment m 0 x := by
  unfold clippedTail tailClip
  rw [interior_one (by norm_num) (by norm_num) (abs_le.mp hx),mul_one]

theorem clippedTail_power (m : ℕ) : Jets (fun (_ : CellIndex hw A) => clippedTail m) 0 := by
  intro n
  let g := fun x => clippedTail m x-expTailMoment m 0 0
  have hf : ContDiff ℝ n (clippedTail m) :=
    (contDiff_infty.mp (expTailMoment_smooth m 0) n).comp (contDiff_id.mul (interior_contDiff ..))
  have hs x (hx : x ≤ -2 ∨ 2 ≤ x) : g x=0 := by
    unfold g clippedTail tailClip
    rw [interior_zero (by norm_num) (by norm_num) hx,mul_zero,sub_self]
  obtain ⟨B,hB,h⟩ := compact_scalar_budget (hf.sub contDiff_const) hs
  have hF := h.add (IteratedBudget.const n (E:=ℝ) (expTailMoment m 0 0))
  have he : g+(fun _ => expTailMoment m 0 0)=clippedTail m := by
    funext x
    simp only [Pi.add_apply,g,sub_add_cancel]
  rw [he] at hF
  exact ⟨B+‖expTailMoment m 0 0‖,by positivity,Eventually.of_forall fun _ => by
    rw [Real.rpow_zero,mul_one]
    exact hF⟩

theorem taylor_moment_difference (hA : 1 ≤ A) :
    Jets (fun (c : CellIndex hw A) t => expTailMoment 3 0 (c.p.tune.b*(c.X+c.localV t))-
      expTailMoment 3 0 (c.p.tune.b*c.X)) (-a-1) := by
  have hB := pull_scalar (ProfileIndex.b_power (hw:=hw) (A:=A))
  have hV := (localV_power hA).const_smul pos hB
  have hX := ((X_power (hw:=hw) hA).const_profile (E:=ℝ)).const_smul pos hB
  have hZ := (hX.add (hV.weaken large (by norm_num [a,l₀,alpha,mu,dExponent])))
  have h₀ := (hX.value_small grow (by norm_num [a,l₀,alpha,mu,dExponent]) (show (0:ℝ)<1 by norm_num))
  have h₁ := (hZ.value_small grow (by norm_num [a,l₀,alpha,mu,dExponent]) (show (0:ℝ)<1 by norm_num))
  have H := (clippedTail_power (hw:=hw) (A:=A) 3).paths_difference grow
    ((ScalarPower.constant (l:=lfilter hw A) (U:=u) 0).const_profile (E:=ℝ))
    hV le_rfl (by norm_num [a,l₀,alpha,mu]) (fun c => c.p.tune.b*c.X)
  have he : (0+(-a+ -1):ℝ)= -a-1 := by ring
  rw [he] at H
  apply H.eq_of_fun
  filter_upwards [h₀,h₁] with c h₀ h₁
  intro t
  have hX' : |c.p.tune.b*c.X| ≤ 1 := by
    simpa only [smul_eq_mul,Real.norm_eq_abs] using h₀ t
  have hZ' : |c.p.tune.b*c.X+c.p.tune.b*c.localV t| ≤ 1 := by
    simpa only [Pi.add_apply,smul_eq_mul,Real.norm_eq_abs] using h₁ t
  simp only [add_zero,smul_eq_mul]
  rw [clippedTail_eq 3 hX',clippedTail_eq 3 hZ',mul_add]

def localTaylor (c : CellIndex hw A) (t : ℝ) :=
  c.p.tune.L*phaseTaylorError c.p.tune.ratio c.p.tune.b c.X c.X₀ (c.localV t)

theorem localTaylor_power (hA : 1 ≤ A) :
    Jets (localTaylor : CellIndex hw A → ℝ → ℝ) (-saving) := by
  have hX : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.X) (-dExponent) := (X_power hA).const_profile
  have hX₀ : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.X₀) (-dExponent) := X₀_power.const_profile
  have hV := localV_power (hw:=hw) hA
  have hA' := hX.add (hV.weaken large (by norm_num [dExponent] : -(1:ℝ) ≤ -dExponent))
  have hS : Jets (fun (c : CellIndex hw A) t =>
      (c.X+c.localV t)^3+(c.X+c.localV t)^2*c.X+(c.X+c.localV t)*c.X^2+c.X^3) (-3*dExponent) := by
    have h₁ := hA'.rpow_nat pos 3
    have h₂ := (hA'.rpow_nat pos 2).rmul pos hX
    have h₃ := hA'.rmul pos (hX.rpow_nat pos 2)
    have h₄ := hX.rpow_nat pos 3
    have he₁ : ((3:ℕ):ℝ)*(-dExponent)= -3*dExponent := by push_cast; ring
    have he₂ : ((2:ℕ):ℝ)*(-dExponent)+(-dExponent)= -3*dExponent := by push_cast; ring
    have he₃ : (-dExponent)+((2:ℕ):ℝ)*(-dExponent)= -3*dExponent := by push_cast; ring
    rw [he₁] at h₁ h₄
    rw [he₂] at h₂
    rw [he₃] at h₃
    exact ((h₁.add h₂).add h₃).add h₄
  have hB := (pull_scalar (ProfileIndex.b_power (hw:=hw) (A:=A))).const_profile (E:=ℝ)
  have hLam := (ratio_power (hw:=hw) hA).const_profile (E:=ℝ)
  have hL := pull_scalar (ProfileIndex.L_power (hw:=hw) (A:=A))
  have hE := (hB.rmul pos hA').comp_fixed_scalar large (by norm_num [a,l₀,alpha,mu,dExponent])
    (expTailMoment_smooth 3 0)
  have hE₀ := (hB.rmul pos hX).comp_fixed_scalar large (by norm_num [a,l₀,alpha,mu,dExponent])
    (expTailMoment_smooth 3 0)
  have hEP₁ := ((((hV.rmul pos hS).rmul pos hE).rmul pos (hB.rpow_nat pos 3)).scale pos (-(1/6:ℝ))).const_smul pos hL
  have hEP₂ := (((((hX.rpow_nat pos 4).rmul pos (taylor_moment_difference hA)).rmul pos (hB.rpow_nat pos 3)).scale pos (-(1/6:ℝ))).const_smul pos hL)
  have hEP₃ := (((((hLam.rmul pos (hX.rpow_nat pos 4)).rmul pos hE₀).rmul pos (hB.rpow_nat pos 3)).scale pos (-(1/6:ℝ))).const_smul pos hL)
  have hGap : Jets (fun (c : CellIndex hw A) (_ : ℝ) => c.X₀-c.X) (dExponent-2-χ) :=
    (X_gap_power hA).const_profile
  have hCub₁ := ((hV.rmul pos (hX₀.add hX)).scale pos 3)
  have hCub₂ := (hV.rpow_nat pos 2).scale pos 3
  have hCub₃ := hLam.rmul pos (((hX₀.rpow_nat pos 2).add
    ((hX₀.rmul pos hX).weaken large (by push_cast; linarith))).add (hX.rpow_nat pos 2))
  have makeCube {f : CellIndex hw A → ℝ → ℝ} {s : ℝ} (hf : Jets f s) :=
    (((hGap.rmul pos hf).rmul pos (hB.rpow_nat pos 2)).scale pos (1/6:ℝ)).const_smul pos hL
  have H := (((((hEP₁.weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent])).add
    (hEP₂.weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent]))).add
    (hEP₃.weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))).add
    ((makeCube hCub₁).weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))).add
    ((makeCube hCub₂).weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))).add
    ((makeCube hCub₃).weaken (b := -saving) large (by norm_num [saving,lengthPower,l₀,alpha,a,mu,dExponent,χ]))
  apply H.eq_of_fun
  refine Eventually.of_forall fun c t => ?_
  rw [localTaylor,phaseTaylor_factored c.index.slope_pos.ne']
  simp only [Pi.add_apply,smul_eq_mul,Function.comp_apply]
  ring

end CellIndex
end KAM.III.History.LoudPhase
