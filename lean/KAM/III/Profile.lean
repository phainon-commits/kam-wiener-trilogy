import KAM.III.Params
import KAM.I.JetFourier
import KAM.I.Wiener
import KAM.II.PacketAverage

/-! The variational profile in radians, with the exact weighted Wiener budget. -/
noncomputable section
namespace KAM.III.Profile
open KAM.I.Strip KAM.II.Packet MeasureTheory Set

def golden : ℝ := (Real.sqrt 5-1)/2
def w (j : ℤ) : ℝ := (((j:ℝ)-golden)^2)⁻¹
def W : ℝ := w 1
def s : ℝ := KAM.III.r+2

theorem golden_bounds : (0.6:ℝ) < golden ∧ golden < 0.7 := by
  have hl : (2.2:ℝ) < Real.sqrt 5 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  have hu : Real.sqrt 5 < (2.4:ℝ) := (Real.sqrt_lt (by norm_num) (by norm_num)).2 (by norm_num)
  unfold golden
  constructor <;> linarith

theorem weight_nonneg (j : ℤ) : 0 ≤ w j := inv_nonneg.mpr (sq_nonneg _)

theorem weight_summable : Summable w := by
  have hweight := (KAM.II.Packet.weight_summable 1 zero_lt_one le_rfl).1
  have hdom (j : ℤ) : w j ≤ 100*KAM.II.Packet.weight 1 j := by
    obtain ⟨hg,hg'⟩ := golden_bounds
    have hd : 1+|(j:ℝ)| ≤ 10*|(j:ℝ)-golden| := by
      rcases (show j ≤ 0 ∨ 1 ≤ j by omega) with h|h
      · have hj : (j:ℝ) ≤ 0 := by exact_mod_cast h
        rw [abs_of_nonpos hj,abs_of_nonpos (by linarith : (j:ℝ)-golden ≤ 0)]
        linarith
      · have hj : (1:ℝ) ≤ j := by exact_mod_cast h
        rw [abs_of_nonneg (zero_le_one.trans hj),
          abs_of_nonneg (by linarith : 0 ≤ (j:ℝ)-golden)]
        linarith
    have hpos : 0 < |(j:ℝ)-golden| := by
      linarith [abs_nonneg (j:ℝ)]
    have hsq := pow_le_pow_left₀ (show 0 ≤ 1+|(j:ℝ)| by positivity) hd 2
    rw [mul_pow,sq_abs] at hsq
    unfold w KAM.II.Packet.weight
    rw [one_mul, mul_one_div, ← one_div]
    refine (div_le_div_iff₀ (sq_pos_of_ne_zero (abs_pos.mp hpos)) (by positivity)).2 ?_
    norm_num at hsq ⊢
    exact hsq
  exact (hweight.mul_left 100).of_nonneg_of_le weight_nonneg hdom

def mass : ℝ := ∑' j, w j

theorem mass_nonneg : 0 ≤ mass := tsum_nonneg weight_nonneg

structure Phase where
  seq : Seq
  weighted : KAM.I.Wiener.Mem (KAM.I.Wiener.weight s) seq
  real : RealSeq seq
  mean_zero : seq 0 = 0

def Phase.zero : Phase := ⟨0, by simp [KAM.I.Wiener.Mem], by intro j; simp, rfl⟩
instance : Nonempty Phase := ⟨Phase.zero⟩
def Phase.val (p : Phase) (x : ℝ) : ℝ := (eval p.seq x).re
def Phase.cost (p : Phase) : ℝ := KAM.I.Wiener.size (KAM.I.Wiener.weight s) p.seq

theorem Phase.cost_nonneg (p : Phase) : 0 ≤ p.cost := by
  unfold Phase.cost KAM.I.Wiener.size
  exact tsum_nonneg fun j => mul_nonneg (KAM.I.Wiener.weight_pos s j).le (norm_nonneg _)

theorem Phase.absSummable (p : Phase) : Summable (fun j => ‖p.seq j‖) := by
  refine p.weighted.of_nonneg_of_le (fun j => norm_nonneg _) (fun j => ?_)
  exact le_mul_of_one_le_left (norm_nonneg _) (KAM.I.Wiener.weight_ge_one (by norm_num [s,r]) j)

theorem Phase.stripMem (p : Phase) : Mem 0 p.seq := by
  change Summable (fun j => KAM.I.Strip.weight 0 j * ‖p.seq j‖)
  simpa [KAM.I.Strip.weight] using p.absSummable

theorem Phase.continuous (p : Phase) : Continuous p.val :=
  Complex.continuous_re.comp (p.stripMem.continuous_eval le_rfl)

theorem Phase.periodic (p : Phase) : Function.Periodic p.val 1 := by
  intro x
  simp only [Phase.val,Complex.ofReal_add,Complex.ofReal_one,eval_periodic]

theorem Phase.zero_cost : Phase.zero.cost = 0 := by simp [Phase.zero,Phase.cost,KAM.I.Wiener.size]
theorem Phase.zero_val (x : ℝ) : Phase.zero.val x = 0 := by simp [Phase.zero,Phase.val,eval]

def phaseExp (p : Phase) (x : ℝ) : ℂ := Complex.exp ((p.val x:ℂ)*Complex.I)

theorem phaseExp_norm (p : Phase) (x : ℝ) : ‖phaseExp p x‖ = 1 := by
  rw [phaseExp,Complex.norm_exp]
  simp

def unitCoeff (f : ℝ → ℂ) (j : ℤ) : ℂ :=
  ∫ x in (0:ℝ)..1, f x*wave (-j) x

theorem coeff_bound {f : ℝ → ℂ} (hf : ∀ x, ‖f x‖ ≤ 1) (j : ℤ) :
    ‖unitCoeff f j‖ ≤ 1 := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a:=(0:ℝ)) (b:=1)
    (f:=fun x => f x*wave (-j) x) (C:=1) (fun x _ => by rw [norm_mul,wave_real,mul_one]; exact hf x)
  simpa [unitCoeff] using h

def weightedScore (f : ℝ → ℂ) : ℝ := ∑' j, w j*‖unitCoeff f j‖
def K : ℝ := sSup (weightedScore '' {f : ℝ → ℂ | Measurable f ∧ ∀ᵐ x ∂volume, ‖f x‖ ≤ 1})

def B (b : ℤ) (p : Phase) : ℝ := ∑' j, w j*‖unitCoeff (phaseExp p) (j-b)‖
def penalty (T z : ℝ) : ℝ := max (1-2*Real.pi*z/T) 0
def objective (T : ℝ) (b : ℤ) (p : Phase) : ℝ := penalty T p.cost * B b p
def C (T : ℝ) : ℝ := if T = 0 then W else sSup (Set.range fun q : ℤ × Phase => objective T q.1 q.2)

theorem B_nonneg (b : ℤ) (p : Phase) : 0 ≤ B b p :=
  tsum_nonneg (fun _ => mul_nonneg (weight_nonneg _) (norm_nonneg _))

theorem B_le_mass (b : ℤ) (p : Phase) : B b p ≤ mass := by
  have hd (j : ℤ) : w j*‖unitCoeff (phaseExp p) (j-b)‖ ≤ w j := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left (coeff_bound (f:=phaseExp p)
      (fun x => (phaseExp_norm p x).le) (j-b)) (weight_nonneg j)
  have hs := weight_summable.of_nonneg_of_le
    (fun j => mul_nonneg (weight_nonneg j) (norm_nonneg _)) hd
  exact hs.tsum_le_tsum hd weight_summable

theorem B_zero (b : ℤ) : B b Phase.zero = w b := by
  unfold B unitCoeff
  simp only [phaseExp,Phase.zero_val,Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul,integral_wave]
  rw [tsum_eq_single b]
  · simp
  · intro j hj
    simp [show b-j ≠ 0 by omega]

theorem penalty_nonneg (T z : ℝ) : 0 ≤ penalty T z := le_max_right _ _

theorem penalty_le_one {T z : ℝ} (hT : 0 < T) (hz : 0 ≤ z) : penalty T z ≤ 1 :=
  max_le (sub_le_self _ (by positivity)) zero_le_one

theorem objective_mass {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase) : objective T b p ≤ mass := by
  unfold objective
  exact (mul_le_mul_of_nonneg_right (penalty_le_one hT p.cost_nonneg) (B_nonneg b p)).trans
    (by simpa using B_le_mass b p)

theorem objective_bdd {T : ℝ} (hT : 0 < T) :
    BddAbove (Set.range fun q : ℤ × Phase => objective T q.1 q.2) := by
  refine ⟨mass, ?_⟩
  rintro _ ⟨⟨b,p⟩,rfl⟩
  exact objective_mass hT b p

theorem objective_le {T : ℝ} (hT : 0 < T) (b : ℤ) (p : Phase) : objective T b p ≤ C T := by
  rw [C,if_neg hT.ne']
  exact le_csSup (objective_bdd hT) ⟨⟨b,p⟩, rfl⟩

theorem W_le_C {T : ℝ} (hT : 0 ≤ T) : W ≤ C T := by
  rcases hT.eq_or_lt with e|e
  · simp [C,← e]
  · simpa [W,objective,penalty,Phase.zero_cost,B_zero] using objective_le e 1 Phase.zero

theorem C_le_mass {T : ℝ} (hT : 0 < T) : C T ≤ mass := by
  rw [C,if_neg hT.ne']
  apply csSup_le (Set.range_nonempty _)
  rintro _ ⟨⟨b,p⟩,rfl⟩
  exact objective_mass hT b p

theorem C_mono {T T' : ℝ} (hT : 0 < T) (h : T ≤ T') : C T ≤ C T' := by
  have hT' := hT.trans_le h
  rw [C,if_neg hT.ne']
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨⟨b,p⟩,rfl⟩
  refine le_trans ?_ (objective_le hT' b p)
  unfold objective
  apply mul_le_mul_of_nonneg_right _ (B_nonneg b p)
  unfold penalty
  gcongr
  exact mul_nonneg (by positivity) p.cost_nonneg

end KAM.III.Profile
