import KAM.III.PairLoudBoundedClock

noncomputable section
namespace KAM.III.History.Loud
open Filter

section
variable {ι : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem IteratedBudget.cmul {n : ℕ} {f g : E → ℂ} {A B : ℝ}
    (hf : IteratedBudget n A f) (hg : IteratedBudget n B g) :
    IteratedBudget n (binomBudget n*A*B) (f*g) := by
  refine ⟨hf.1.mul hg.1,fun j hj x => ?_⟩
  have H := norm_iteratedFDeriv_mul_le hf.1 hg.1 x (by exact_mod_cast hj)
  refine H.trans ?_
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), (j.choose i:ℝ)*A*B := by
      apply Finset.sum_le_sum
      intro i hi
      have hii : i ≤ j := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hji : j-i ≤ j := Nat.sub_le ..
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hf.2 i (hii.trans hj) x) (by positivity))
        (hg.2 (j-i) (hji.trans hj) x) (norm_nonneg _) (by positivity [hf.nonneg])
    _ ≤ binomBudget n*A*B := by
      rw [← Finset.sum_mul,← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (Finset.single_le_sum
        (fun k _ => by positivity : ∀ k ∈ Finset.range (n+1), 0 ≤ ∑ i ∈ Finset.range (k+1), (k.choose i:ℝ))
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) hf.nonneg) hg.nonneg

theorem ProfilePower.cmul {l : Filter ι} {U : ι → ℝ} {f g : ι → E → ℂ} {a b : ℝ}
    (hU : ∀ᶠ i in l, 0 < U i) (hf : ProfilePower l U f a) (hg : ProfilePower l U g b) :
    ProfilePower l U (fun i => f i*g i) (a+b) := by
  intro n
  obtain ⟨A,hA,ha⟩ := hf n
  obtain ⟨B,hB,hb⟩ := hg n
  refine ⟨binomBudget n*A*B,by positivity [binomBudget_nonneg n],?_⟩
  filter_upwards [hU,ha,hb] with i hU ha hb
  exact (IteratedBudget.cmul ha hb).mono (le_of_eq (by rw [Real.rpow_add hU]; ring))

end

end KAM.III.History.Loud

namespace KAM.III.History.LoudPhase
open Loud Filter Set KAM.II.Packet

theorem waveR_smooth : ContDiff ℝ (⊤ : ℕ∞) waveR := by
  unfold waveR KAM.I.Strip.wave
  exact Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)

theorem mask_smooth : ContDiff ℝ (⊤ : ℕ∞) mask := contDiff_const.sub waveR_smooth

namespace CellIndex
variable {ω A : ℝ} {hw : Irrational ω}

def δswitch : ℝ := 1/100

def mOuter (x : Angles) : ℝ := δswitch*(chartMask (x 1)*chartMask (x 0))
def mInner (c : CellIndex hw A) (x : Angles) := δswitch*(chartMask (shapedY c.index.βY x)*fastMask (x 3))

theorem inner_switch_mask (c : CellIndex hw A) (x : Angles) :
    c.index.profileInnerMask 1 x=c.mInner x/c.p.tune.L := by
  unfold ProfileIndex.profileInnerMask mInner δswitch
  rw [c.index.lift.switch]
  ring

theorem mOuter_power : Jets (fun (_ : CellIndex hw A) => mOuter) 0 := by
  intro n
  obtain ⟨C,hC,h⟩ := outerMask_budget n
  refine ⟨δswitch*C,by positivity [show 0 < δswitch by norm_num [δswitch]],Eventually.of_forall fun _ => ?_⟩
  rw [Real.rpow_zero,mul_one]
  have hh := h.const_smul δswitch
  rw [show |δswitch|=δswitch by norm_num [δswitch]] at hh
  exact hh

theorem mInner_power : Jets (mInner : CellIndex hw A → Angles → ℝ) 0 := by
  intro n
  obtain ⟨C,hC,h⟩ := innerMask_budget n
  refine ⟨δswitch*C,by positivity [show 0 < δswitch by norm_num [δswitch]],Eventually.of_forall fun c => ?_⟩
  rw [Real.rpow_zero,mul_one]
  have hh := (h c.index.βY c.index.βY_range).const_smul δswitch
  rw [show |δswitch|=δswitch by norm_num [δswitch]] at hh
  exact hh

def localInner (c : CellIndex hw A) (l t : ℝ) := c.index.innerDisplacement l (c.localAngles t)

def localW (c : CellIndex hw A) (l t : ℝ) : Angles :=
  c.localAngles t+c.localInner l t • c.p.anglePath 1

def localOuterMask (c : CellIndex hw A) (l t : ℝ) := mOuter (c.localW l t)
def leadingOuter (c : CellIndex hw A) (t : ℝ) := mOuter (c.localAngles t)
def leadingInner (c : CellIndex hw A) (t : ℝ) := c.mInner (c.localAngles t)

def innerWavePhase (c : CellIndex hw A) (t : ℝ) :=
  c.leadingInner t+c.p.tune.L*(c.p.outerProfile smoothShapes 0 (c.localW 1 t)-
    c.p.outerProfile smoothShapes 0 (c.localW 0 t))

theorem localInner_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun c : CellIndex hw A => c.localInner l) (-2.698) :=
  (pull_jets (ProfileIndex.inner_profile_power h hA l)).along_small_path large (pathOffset_power hA) le_rfl initialAngles

theorem localDisplace_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun (c : CellIndex hw A) t => c.localInner l t • c.p.anglePath 1) (-1.698) := by
  have H := (localInner_power h hA l).scalar_vector (v:=fun c : CellIndex hw A => c.p.anglePath 1) pos (pull_scalar (f:=fun i : ProfileIndex hw A => ‖i.p.anglePath 1‖) (ProfileIndex.axes_power (hw:=hw) (A:=A)).1)
  simpa only [show (-2.698:ℝ)+1=(-1.698:ℝ) by norm_num] using H

theorem localW_offset_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun (c : CellIndex hw A) t => c.pathOffset t+c.localInner l t • c.p.anglePath 1) 0 :=
  (pathOffset_power hA).add ((localDisplace_power h hA l).weaken large (by norm_num : (-1.698:ℝ)≤0))

theorem outer_mask_error_power (h : Realization hw) (hA : 1 ≤ A) (l : ℝ) :
    Jets (fun (c : CellIndex hw A) t => c.localOuterMask l t-c.leadingOuter t) (-1.698) :=
  by simpa only [localOuterMask,localW,leadingOuter,localAngles,zero_add] using
    mOuter_power.paths_difference grow (pathOffset_power hA) (localDisplace_power h hA l)
      le_rfl (by norm_num) initialAngles

theorem leadingInner_power (hA : 1 ≤ A) : Jets (leadingInner : CellIndex hw A → ℝ → ℝ) 0 :=
  mInner_power.along_small_path large (pathOffset_power hA) le_rfl initialAngles

theorem innerWave_error_power (h : Realization hw) (hA : 1 ≤ A) :
    Jets (fun (c : CellIndex hw A) t => c.innerWavePhase t-c.leadingInner t) (fD.height+1) := by
  have hV := ((leadingInner_power (hw:=hw) hA).const_smul pos (pull_scalar ProfileIndex.inverse_L_power)).scalar_vector (v:=fun c : CellIndex hw A => c.p.anglePath 1) pos
    (pull_scalar (f:=fun i : ProfileIndex hw A => ‖i.p.anglePath 1‖) (ProfileIndex.axes_power (hw:=hw) (A:=A)).1)
  have hF := (pull_jets (ProfileIndex.outer_profile_power (hw:=hw) hA 0)).paths_difference
    grow (localW_offset_power h hA 0) hV le_rfl (by norm_num [lengthPower,l₀,alpha]) initialAngles
  have H := hF.const_smul pos (pull_scalar ProfileIndex.L_power)
  have hP : lengthPower+(fD.height+(-lengthPower+0+1))=fD.height+1 := by ring
  rw [hP] at H
  apply H.eq_of_fun
  refine Eventually.of_forall fun c t => ?_
  have he : c.localInner 1 t-c.localInner 0 t=c.leadingInner t/c.p.tune.L := by
    simp only [localInner,ProfileIndex.innerDisplacement,ProfileIndex.inner_eq,ProfileIndex.innerSP,Pi.add_apply,
      leadingInner,ProfileIndex.profileInnerMask,one_mul,zero_mul,zero_div,zero_add,mInner,δswitch]
    rw [c.index.lift.switch]
    ring
  have hEW : c.localW 1 t=c.localW 0 t+(c.leadingInner t/c.p.tune.L) • c.p.anglePath 1 := by
    unfold localW
    rw [← he,sub_smul]
    abel
  rw [innerWavePhase,hEW]
  simp only [localW,localAngles,smul_eq_mul,div_eq_mul_inv]
  rw [mul_comm (c.p.tune.L)⁻¹ (c.leadingInner t)]
  abel

end CellIndex
end KAM.III.History.LoudPhase
