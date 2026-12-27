import KAM.Supplement.ExtendHigh
import KAM.Supplement.ExtendNear
import KAM.III.FlowStage
import KAM.III.FlowLink
import KAM.III.FlowUniform
import KAM.III.FlowFast
import KAM.III.FlowFlight
import KAM.III.FlowDrive
import KAM.III.FlowCompare
import KAM.III.FlowEdge

import KAM.III.FlowPrefix
import KAM.III.FlowPowers
import KAM.III.FlowPrice

/-! Momentum and analytic bounds for the retained prefixes. -/
noncomputable section
namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II

variable {ρ R M N ω B : ℝ} {F u v w ξ ζ : Strip.Seq} {z : ℂ}

variable {hw : Irrational ω} {P : ℕ}

theorem prefix_inverseR (h : ReadyPairs hw) (j : ℕ)
    (hp : 0 < ρ) (he : u-translate (-ω) u = v) (hv : Mem ρ v)
    (hb : ∀ z ∈ tube ρ, ‖eval v z‖ ≤ B) :
    size ρ ((early (h.P j)).indicator u) ≤ invCost * (h.P j:ℝ) * B := by
  let P := h.P j
  have hP : 0 < P := ReadyPairs.den_pos hw _
  have hp₁ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hd := prefix_sum (B := P-1) hw (pow_pos hp₁ 2) (fun i hi hi' =>
    High.before_den (k := h.index j+1) hw hi (show i < P by omega))
  have hC := Real.sqrt_pos_of_pos spacingConstant_pos
  have hs (t : Finset ℤ) (ht : ∀ k ∈ t, k ∈ early P) :
      ∑ i ∈ t, ((chord ω i)⁻¹)^2 ≤ (Real.sqrt spacingConstant * (P:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt spacingConstant_pos.le]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hd
    exact fun k hk => (Wiener.mem_indices _ _).mpr (Nat.le_sub_one_of_lt (ht k hk).2)
  have hh := energy_open hp (fun _ _ hr => (hv.restrict hr.le).1) (fun z hz => hb z hz.le)
  have hu (k) (hk : k ∈ early P) :
      mass (ρ-0) ((early P).indicator u) k ≤ (chord ω k)⁻¹ * mass ρ v k := by
    rw [sub_zero,← backward_mass hk.1 hw he,mass,Set.indicator_of_mem hk]
    exact le_rfl
  have hz (k) (hk : k ∉ early P) : (early P).indicator u k = 0 :=
    Set.indicator_of_notMem hk _
  have ha := hh.of_bound (mul_pos hC hp₁).le (fun i => (chord ω i)⁻¹) hs hu hz
  simpa only [sub_zero,invCost,← mul_assoc,P] using ha.2

theorem first_boundR (h : ReadyPairs hw) (j : ℕ)
    (hp : 0 < ρ) (hg : Guard (h.P j) ρ)
    (hz : ξ 0 = 0) (hx : Mem (ρ+ρ) ξ) (hu : Mem ρ u)
    (he : u-translate (-ω) u = v) (hv : Mem ρ v)
    (hb : ∀ z ∈ tube ρ, ‖eval v z‖ ≤ B) :
    size ρ ξ ≤ invCost * (h.P j:ℝ) * B + size ρ (u-ξ) + (h.P j:ℝ)⁻¹ * size (ρ+ρ) ξ := by
  have ht := restrict_tail hx (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _) :
    0 < (h.P j:ℝ)) hg
  have hm := (hx.restrict (show ρ ≤ ρ+ρ by linarith)).1
  have hj := join_bound hz hu (hm.sub hu).1 ht.1
  rw [size_rev ρ ξ u] at hj
  exact hj.trans (add_le_add (add_le_add_left (prefix_inverseR h j hp he hv hb) _) ht.2)

theorem Path.edge_boundR {H J : ℂ → ℂ} {G W : ℝ}
    (h : ReadyPairs hw) (j : ℕ) (hp : 0 < ρ) (hg : Guard (h.P j) ρ)
    (p : Path ω F u ξ v ρ R H) (q : Path ω F u ζ w ρ R J) (a : Anchor ω F u R M N)
    (hx : size ρ (edge ω ξ) ≤ B) (hy : size ρ (edge ω ζ) ≤ B)
    (hm : Mem (ρ+ρ) (ξ-ζ)) (hH : ∀ z ∈ tube ρ, ‖H z‖ ≤ G)
    (hJ : ∀ z ∈ tube ρ, ‖H z-J z‖ ≤ W) :
    let E := size ρ (edge ω ξ-edge ω ζ)
    let X := size ρ (ξ-ζ)
    let p' := (h.P j:ℝ)
    E ≤ invCost*p' * sourceBill M N B G W X E +
      (4*(M*X)*B+1/4*E) + p'⁻¹ * (2 * size (ρ+ρ) (ξ-ζ)) := by
  have x := p.box
  have y := q.box
  have hc := source_sub ω u ξ ζ
  have hz : (edge ω ξ-edge ω ζ) 0 = 0 := by simp [edge_mean]
  have ht := edge_mem ω hm
  rw [← edge_linear] at ht
  have hu := ((a.current_mem x).sub (a.current_mem y)).1
  have hv := ((a.source_mem x).sub (a.source_mem y)).1
  have hd := first_boundR h j hp hg hz ht.1 hu hc hv
    (fun z hz => p.source_change q a hx hy hz (hH z hz) (hJ z hz))
  exact hd.trans (add_le_add (add_le_add_right (a.current_change x y hx) _)
    (mul_le_mul_of_nonneg_left ht.2 (by positivity)))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open Filter

namespace Under

variable {p x y a b c : ℝ}

theorem pairR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw) (j : ℕ) :
    Under (h.P j) (h.U j) 0.5 := by
  refine ⟨Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _),Nat.cast_nonneg _,?_⟩
  rw [show (0.5:ℝ) = 1/2 by norm_num,← Real.sqrt_eq_rpow]
  exact Real.le_sqrt (by positivity) (by positivity) |>.mpr (by exact_mod_cast (h.P_bounds j).1)

end Under

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}

variable {A B q b y : ℝ}

theorem half_UR (h : ReadyPairs hw) (j : ℕ) :
    High.H (h.P j) ≤ 2*(h.U j:ℝ) := by
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  refine (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (0.49999:ℝ) ≤ 1/2)).trans ?_
  rw [← Real.sqrt_eq_rpow]
  have he : (h.P j:ℝ) ≤ 2*(h.U j:ℝ)^2 := by exact_mod_cast (h.P_bounds j).2
  exact Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (h.U j:ℝ)]⟩

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)
open Filter

structure StageR {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)
    (C t : ℝ) (j K L : ℕ) : Prop where
  reg : Shell.Regime ω 2 h.γ C r
  ht : 0 < t
  small : 3*t ≤ Shell.small 2 C r
  one : t ≤ 1
  spare : 2*High.costD 0*(8*t) ≤ 1/512
  split : K = ⌊High.H (h.P (j+1))⌋₊
  lo : K ≤ L
  hi : (L:ℝ) ≤ High.M (h.P (j+1))
  guard : Guard (h.P (j+1)) (radius L)
  valid : Budget (h.P (j+1)) (High.gamma (h.P (j+1)) t) (rate (h.P (j+1)))
    (window movement drive (h.P (j+1)) t) movement drive

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

namespace StageR

theorem big (s : StageR h C t j K L) : 1 ≤ (h.P (j+1):ℝ) :=
  by have := s.ht; exact Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)

theorem Kpos (s : StageR h C t j K L) : 0 < K := s.split.symm ▸ (High.natural_split s.big).1

theorem Lpos (s : StageR h C t j K L) : 0 < L := s.Kpos.trans_le s.lo

theorem Hpos (s : StageR h C t j K L) : 1 ≤ High.H (h.P (j+1)) :=
  Real.one_le_rpow s.big (by norm_num)

theorem Kl (s : StageR h C t j K L) : High.H (h.P (j+1)) ≤ (K:ℝ)+1 := by
  rw [s.split]; exact (Nat.lt_floor_add_one _).le

theorem Ku (s : StageR h C t j K L) : (K:ℝ) ≤ High.H (h.P (j+1)) := by
  rw [s.split]; exact Nat.floor_le (zero_le_one.trans s.Hpos)

theorem force_small (s : StageR h C t j K L) (hf : ‖f‖ ≤ t) : ‖f‖ ≤ Shell.small 2 C r := by
  linarith [s.small,s.ht]

theorem anchor (s : StageR h C t j K L) (hf : ‖f‖ ≤ t) :
    Anchor ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) (radius K)
      (rate (h.P (j+1))) (rate (h.P (j+1))) := by
  have hu := Relative.prefix_solutionR s.reg hw (s.force_small hf) s.Kpos
  have hR : 8*radius K = Slow.width K := by unfold radius; ring
  have hl : 8*radius K ≤ (1/32:ℝ)/K := by
    rw [hR]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  have he (i : ℕ) (hi : i = 2 ∨ i = 3) {δ : ℝ} (hd : Slow.budgetR i δ) (hδ : δ ≤ 0.14) :
      Mem (8*radius K) (Slow.jet i (Relative.prefixLift ω f K)) ∧
      size (8*radius K) (Slow.jet i (Relative.prefixLift ω f K)) ≤ rate (h.P (j+1)) := by
    rw [hR]
    have hi' : Slow.constant i ≤ slowFactor := by
      unfold slowFactor
      rcases hi with rfl|rfl <;> linarith [Slow.constant_pos 2,Slow.constant_pos 3]
    obtain ⟨hm,hb⟩ := Slow.slow_momentR h s.reg j (s.force_small hf) s.Ku hd
    have hc := Slow.constant_pos i
    refine ⟨hm,(hb.trans (mul_le_of_le_one_right (by positivity) (hf.trans s.one))).trans ?_⟩
    exact mul_le_mul hi' (Real.rpow_le_rpow_of_exponent_le s.big hδ) (by positivity)
      (zero_le_one.trans slowFactor_one)
  have h₂ := he 2 (.inl rfl) (δ := 0.0484) (by simpa using Slow.budget_twoR) (by norm_num)
  have h₃ := he 3 (.inr rfl) (δ := 0.14) (by simpa using Slow.budget_threeR) le_rfl
  refine ⟨radius_pos s.Kpos,(hu.mem.restrict hl).1,(hu.deriv.restrict hl).1,
    (hu.deriv.restrict hl).2.trans hu.small,h₂.1,h₂.2,h₃.1,h₃.2,?_⟩
  intro z hz
  exact hu.exact_eq z (le_trans hz (by linarith [radius_pos s.Kpos]))

end StageR

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

theorem StageR.new (s : StageR h C t j K L) (hf : ‖f‖ ≤ t) (hp : proj L f = f) :
    ∃ ξ, Link ω t K L f ξ := by
  have h₁ := High.costD_pos 0
  have hb : 2*High.costD 0*(8*‖f‖) ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (by norm_num)) (by positivity)).trans s.spare
  have h₂ : 2*High.costD 0*‖f‖ ≤ 1/512 :=
    (mul_le_mul_of_nonneg_left (show ‖f‖ ≤ 8*‖f‖ by linarith [norm_nonneg f])
      (by positivity)).trans hb
  obtain ⟨ξ,b,hx⟩ := Relative.good_prefixR h s.reg (j+1) (s.force_small hf) h₂ s.split s.lo s.hi
  have hk := Relative.spare s.big (by positivity) hb s.Kpos s.Ku
  have he := b.eqn
  unfold Relative.prefixLift at he
  rw [hp] at he
  refine ⟨ξ,hf,hp,b.mem,hx.trans ?_,b.real,he⟩
  rw [radius,le_div_iff₀ (by norm_num)]
  unfold High.gamma at hk ⊢
  linarith only [hk]

theorem Link.boxR (x : Link ω t K L f ξ) (s : StageR h C t j K L) :
    Box (radius L) (radius K) ξ := by
  have hn := radius_pos s.Lpos
  have h₁ := (le_add_of_nonneg_right hn.le).trans (radius_le s.Lpos)
  have hr := x.mem.restrict h₁
  exact ⟨hn.le,radius_anti s.Kpos s.lo,hr.1,hr.2.trans x.small⟩

theorem Link.solutionR (x : Link ω t K L f ξ) (s : StageR h C t j K L) :
    Solution ω ((1/32:ℝ)/L) (Jet.unpack r f) (axis ω r 0 f) :=
  (finite_prefix s.reg hw le_rfl s.Lpos (s.force_small x.low) x.finite).1

theorem Link.heightR (x : Link ω t K L f ξ) (s : StageR h C t j K L) {z : ℂ}
    (hz : z ∈ tube (radius L)) :
    Newton.lift (axis ω r 0 f) z ∈ tube (1/(L:ℝ)) := by
  have hl := s.Lpos
  have he := Shell.real_height (x.solutionR s) (Jet.unpack_real _ _).2 (lt_of_le_of_lt hz (radius_gap hl))
  refine he.trans ?_
  have ht : |z.im| < (1/32:ℝ)/L := lt_of_le_of_lt hz (radius_gap hl)
  have h' : (1/32:ℝ)/L = (1/32)*(1/(L:ℝ)) := by ring
  linarith [show 0 < 1/(L:ℝ) by positivity]

theorem Link.pathR (x : Link ω t K L f ξ) (s : StageR h C t j K L) :
    Path ω (Jet.unpack r (proj K f)) (Relative.prefixLift ω f K) ξ
      (axis ω r 0 f) (radius L) (radius K) (highEval ω K f) := by
  refine ⟨x.boxR s,x.chart,?_⟩
  intro z hz
  have hh := x.heightR s hz
  have he := (x.solutionR s).exact_eq z (le_trans hz (radius_gap s.Lpos).le)
  have h₀ := (force_of_proj r x.finite).1 (1/L)
  have h₁ := (force_of_proj r (Wiener.proj_idem K f)).1 (1/L)
  rw [highEval,map_sub,h₀.eval_sub h₁ hh]
  unfold defect at he ⊢
  linear_combination he

theorem Link.path_atR (x : Link ω t K L f ξ) (s : StageR h C t j K L) (hfg : proj K g = proj K f) :
    Path ω (Jet.unpack r (proj K g)) (Relative.prefixLift ω g K) ξ
      (axis ω r 0 f) (radius L) (radius K) (highEval ω K f) := by
  rw [Relative.prefixLift,hfg]
  exact x.pathR s

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open Filter

theorem stage_lateR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) :
    ∀ᶠ j : ℕ in atTop, ∀ t : ℝ, 0 < t → 3*t ≤ Shell.small 2 C r → t ≤ 1 →
    2*High.costD 0*(8*t) ≤ 1/512 → ∀ K L : ℕ, K = ⌊High.H (h.P (j+1))⌋₊ →
    K ≤ L → (L:ℝ) ≤ High.M (h.P (j+1)) → StageR h C t j K L := by
  have ht := next_topR h
  filter_upwards [ht.eventually (budget_late movement_pos.le drive_pos.le slowFactor_one),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<0.1)).comp ht).eventually (eventually_ge_atTop 40960)]
    with j hb h₁
  intro t ht hs ho hr K L hk hl hm
  have hp : 1 ≤ (h.P (j+1):ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hK : 0 < K := hk.symm ▸ (High.natural_split hp).1
  exact ⟨reg,ht,hs,ho,hr,hk,hl,hm,tail_guard hp (hK.trans_le hl) hm h₁,hb t ht.le ho⟩

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}
open KAM.III.Moment

variable {n : ℕ}
open KAM.III.Lattice
open Filter

theorem fastRadius_posR {η : ℝ} (reg : Shell.Regime ω 2 η C r) : 0 < fastRadius C := by
  have hs := Shell.small_pos 2 reg.positive r
  have hd := High.costD_pos 0
  unfold fastRadius
  positivity

theorem late_stagesR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r) :
    ∀ᶠ j : ℕ in atTop,
      let p := (h.P (j+1):ℝ)
      Threshold p ∧ ∀ t, 0 < t → t ≤ fastRadius C →
        StageR h C t j ⌊High.H p⌋₊ ⌊High.M p⌋₊ := by
  filter_upwards [stage_lateR h reg,(next_topR h).eventually threshold_late] with j hs hb
  refine ⟨hb,?_⟩
  intro t ht ha
  obtain ⟨hu,ht₁,ht₂⟩ := (show t ≤ 1 ∧ t ≤ Shell.small 2 C r/3 ∧
    t ≤ (1/512:ℝ)/(2*High.costD 0*8) by simpa [fastRadius] using ha)
  have hd := High.costD_pos 0
  have h₂ := (le_div_iff₀ (by positivity : 0 < 2*High.costD 0*8)).mp ht₂
  have hp := hb.pos
  exact hs t ht (by linarith only [ht₁]) hu (by linarith only [h₂]) _ _ rfl
    (High.natural_split hb.one).2.1 (Nat.floor_le (by unfold High.M; positivity))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

theorem StageR.travel (s : StageR h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L g ζ)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let v := axis ω r 0 f-axis ω r 0 g
    Mem (Slow.width L) v ∧ size (Slow.width L) v ≤
      High.costD 0*(h.P (j+1):ℝ)^2*unitStep S f g :=
  axis_displacementR h s.reg (j+1) s.Lpos s.hi x.finite y.finite
    (by linarith [s.small,x.low,y.low,norm_sub_le f g]) hs ha

theorem StageR.charts (s : StageR h C t j K L) (x : Link ω t K L f ξ) (y : Link ω t K L g ζ)
    (he : proj K f = proj K g) (hs : 1 ≤ S) (ha : Away S (f-g)) :
    size (Slow.width L) (ξ-ζ) ≤ movement*(h.P (j+1):ℝ)^2*unitStep S f g := by
  have a := Relative.prefix_solutionR s.reg hw (s.force_small x.low) s.Kpos
  have hb : Slow.width L + radius K ≤ (1/32:ℝ)/K := by
    have hh := Relative.width_anti s.Kpos s.lo
    unfold radius
    linarith [Relative.width_pos s.Kpos, Relative.width_spare s.Kpos s.lo]
  obtain ⟨hu,hu'⟩ := a.deriv.restrict hb
  have hd := x.chart.dist (y.path_atR s he).chart (Relative.width_pos s.Lpos).le
    (a.mem.restrict hb).1 hu (hu'.trans (a.small.trans (by norm_num))) x.mem y.mem x.small y.small
  exact hd.trans ((mul_le_mul_of_nonneg_left (s.travel x y hs ha).2
    (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by unfold movement; ring))

theorem StageR.high_small (s : StageR h C t j K L) :
    High.H (h.P (j+1)) * High.gamma (h.P (j+1)) t * (h.P (j+1):ℝ)^2 ≤ 1 := by
  let p := (h.P (j+1):ℝ)
  have hp : 1 ≤ p := s.big
  have hp' := zero_lt_one.trans_le hp
  have hH : 0 < High.H p := zero_lt_one.trans_le s.Hpos
  unfold High.gamma
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left (by positivity : 0 ≤ (High.H p)^(-r)) s.one) hH.le) (sq_nonneg p)).trans ?_
  unfold High.H
  rw [← Real.rpow_mul hp'.le,← Real.rpow_two,← Real.rpow_add hp',← Real.rpow_add hp']
  exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [r])

theorem StageR.band_away (s : StageR h C t j K L) (f : X) :
    Away (High.H (h.P (j+1))) (f-proj K f) :=
  away_sub (Wiener.proj_idem _ _).symm s.Kl

theorem Link.high_boundR (x : Link ω t K L f ξ) (s : StageR h C t j K L)
    {z : ℂ} (hz : z ∈ tube (radius L)) :
    ‖highEval ω K f z‖ ≤ drive*High.gamma (h.P (j+1)) t := by
  have hl := s.Lpos
  have hh : Newton.lift (axis ω r 0 f) z ∈ tube (2/(L:ℝ)) :=
    le_trans (show |(Newton.lift (axis ω r 0 f) z).im| ≤ 1/L from x.heightR s hz)
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity))
  have hp := band_support s.lo x.finite
  have hb := force_bound hl hp s.Hpos (s.band_away f)
  have h₀ := forceCost_pos
  have h₁ := zero_lt_one.trans_le s.Hpos
  exact (((force_of_proj r hp).1 _).eval_bound hh).trans (hb.trans
    ((mul_le_mul (mul_le_mul_of_nonneg_right force_le_drive (by positivity))
      ((high_norm _ f).trans x.low) (norm_nonneg _) (by have := drive_pos; positivity)).trans_eq
       (by unfold High.gamma; ring)))

theorem Link.high_lipR (y : Link ω t K L g ζ) (s : StageR h C t j K L)
    {z z' : ℂ} (hz : z ∈ tube (1/(L:ℝ))) (hz' : z' ∈ tube (1/(L:ℝ))) :
    ‖eval (Jet.unpack r (g-proj K g)) z-eval (Jet.unpack r (g-proj K g)) z'‖ ≤
      slopeCost * (High.H (h.P (j+1)) * High.gamma (h.P (j+1)) t) * ‖z-z'‖ := by
  have hl := s.Lpos
  have hh : 1/(L:ℝ) < 2/(L:ℝ) := div_lt_div_of_pos_right (by norm_num) (by positivity)
  have hp := band_support s.lo y.finite
  obtain ⟨hm,hb⟩ := slope_bound hl hp s.Hpos (s.band_away g)
  refine increment (tube_convex _) (fun u hu => ((force_of_proj r hp).1 _).hasDeriv
    (lt_of_le_of_lt hu hh)) ?_ hz' hz
  intro u hu
  have h₀ := slopeCost_pos
  have h₁ := zero_lt_one.trans_le s.Hpos
  refine (hm.eval_bound (le_trans hu hh.le)).trans (hb.trans
    ((mul_le_mul_of_nonneg_left ((high_norm _ g).trans y.low) (by positivity)).trans_eq ?_))
  rw [sub_eq_add_neg,Real.rpow_add h₁,Real.rpow_one,High.gamma]
  ring

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

theorem StageR.high_change (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) (z : ℂ) (hz : z ∈ tube (radius L)) :
    ‖highEval ω K f z-highEval ω K g z‖ ≤ 2*drive*unitStep S f g := by
  let p := (h.P (j+1):ℝ)
  let v := Newton.lift (axis ω r 0 f) z
  let v' := Newton.lift (axis ω r 0 g) z
  let w := unitStep S f g
  have hp : 0 < p := zero_lt_one.trans_le s.big
  have hw : 0 ≤ w := step_nn hs f g
  have hl := s.Lpos
  have hh : v ∈ tube (2/L) :=
    le_trans (show |v.im| ≤ 1/L from x.heightR s hz)
      (div_le_div_of_nonneg_right (by norm_num : (1:ℝ) ≤ 2) (by positivity))
  have hfg : proj L (f-g) = f-g := by rw [map_sub,x.finite,y.finite]
  have hcost : ‖eval (Jet.unpack r (f-g)) v‖ ≤ drive*w :=
    (((force_of_proj r hfg).1 _).eval_bound hh).trans
      ((force_bound hl hfg hs ha).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_right force_le_drive hw))
  have hb : ‖v-v'‖ ≤ movement*p^2*w := by
    unfold v v' Newton.lift
    rw [add_sub_add_left_eq_sub]
    have hA := (x.solutionR s).mem
    have hB := (y.solutionR s).mem
    rw [← hA.eval_sub hB (le_trans hz (radius_gap hl).le)]
    obtain ⟨hm,hcost'⟩ := s.travel x y hs ha
    have h₀ : radius L ≤ Slow.width L :=
      (le_add_of_nonneg_right (radius_pos hl).le).trans (radius_le hl)
    exact (hm.eval_bound (le_trans hz h₀)).trans (hcost'.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by unfold movement; linarith [High.costD_pos 0]) (sq_nonneg p)) hw))
  have hv : ‖eval (Jet.unpack r (g-proj K g)) v-eval (Jet.unpack r (g-proj K g)) v'‖ ≤ drive*w := by
    have hc := slopeCost_pos
    have hm := movement_pos
    have hH := zero_lt_one.trans_le s.Hpos
    have ht := gamma_nn hp s.ht.le
    refine (y.high_lipR s (x.heightR s hz) (y.heightR s hz)).trans
      ((mul_le_mul_of_nonneg_left hb (by positivity)).trans ?_)
    have hq := mul_le_of_le_one_right (show 0 ≤ slopeCost*movement*w by positivity) s.high_small
    have hr := mul_nonneg forceCost_pos.le hw
    change slopeCost * (High.H p * High.gamma p t) * (movement*p^2*w) ≤ drive*w
    unfold drive
    linarith only [hq,hr]
  have he' : highEval ω K f z =
      eval (Jet.unpack r (f-g)) v + eval (Jet.unpack r (g-proj K g)) v := by
    have ha' := (force_of_proj r hfg).1 (2/L)
    have hb' := (force_of_proj r (band_support s.lo y.finite)).1 (2/L)
    rw [← ha'.eval_add hb' hh,← map_add,show f-g+(g-proj K g) = f-proj K f by rw [he]; abel]
    rfl
  rw [he',add_sub_assoc]
  exact (norm_add_le ..).trans ((add_le_add hcost hv).trans_eq (by unfold w; ring))

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

theorem StageR.check (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g))
    (hx : budgetEdge ω L ξ ≤ 2*limit (h.P (j+1)) t)
    (hy : budgetEdge ω L ζ ≤ 2*limit (h.P (j+1)) t) :
    let u := Relative.prefixLift ω f K
    size (radius L) (edge ω ξ-edge ω ζ) ≤ costEdge*(h.P (j+1):ℝ)*unitStep S f g ∧
    ∀ z ∈ tube (radius L), ‖eval (source ω u ξ-source ω u ζ) z‖ ≤ costSource*unitStep S f g := by
  rw [← window_eq] at hx hy
  have a := s.anchor x.low
  have hx' := x.pathR s
  have hy' := y.path_atR s he
  have hnn := (radius_pos s.Lpos).le
  have hd := x.mem.sub y.mem
  have hw := radius_le s.Lpos
  have hr := hd.1.restrict hw
  have hm := s.charts x y he hs ha
  have hX := ((hd.1.restrict ((le_add_of_nonneg_right hnn).trans hw)).2).trans hm
  have hG (z) (hz : z ∈ tube (radius L)) := x.high_boundR s hz
  have hJ := s.high_change x y he hs ha
  have hb := Path.edge_boundR h (j+1) (radius_pos s.Lpos) s.guard hx' hy' a hx hy hr.1 hG hJ
  have hp := s.valid.hp
  have hv := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (hr.2.trans hm) (by norm_num : (0:ℝ) ≤ 2)) (inv_nonneg.mpr hp.le)
  obtain ⟨h₁,h₂⟩ := s.valid.absorption (step_nn hs f g) hX (size_nonneg ..)
    (size_nonneg ..) (hb.trans (add_le_add_right hv _))
  exact ⟨h₁,fun z hz => (hx'.source_change hy' a hx hy hz (hG z hz) (hJ z hz)).trans h₂⟩

theorem StageR.rough (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    size (radius L) (edge ω ξ-edge ω ζ) ≤ 2*(movement*(h.P (j+1):ℝ)^2*unitStep S f g) := by
  have hm := (x.mem.sub y.mem).1
  have hn := (le_add_of_nonneg_right (radius_pos s.Lpos).le).trans (radius_le s.Lpos)
  have hd := hm.restrict hn
  rw [edge_linear]
  exact (edge_mem ω hd.1).2.trans (mul_le_mul_of_nonneg_left
    (hd.2.trans (s.charts x y he hs ha)) (by norm_num))

theorem edge_triangleR (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) :
    budgetEdge ω L ξ ≤ size (radius L) (edge ω ξ-edge ω ζ) + budgetEdge ω L ζ := by
  have h₁ := (edge_mem ω (x.boxR s).mem).1
  have h₂ := (edge_mem ω (y.boxR s).mem).1
  have he := ((h₁.sub h₂).1.add h₂).2
  rw [sub_add_cancel] at he
  exact he

end KAM.III.Flow

namespace KAM.III.Flow
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux
open KAM.II
open Wiener (X proj)

variable {ω C t S : ℝ} {hw : Irrational ω} {h : ReadyPairs hw} {j K L : ℕ}
  {f g d : X} {ξ ζ : Strip.Seq}

theorem StageR.start (s : StageR h C t j K L) (hf : ‖f‖ ≤ t) :
    Link ω t K L (proj K f) 0 := by
  have hu := Relative.prefix_solutionR s.reg hw (s.force_small hf) s.Kpos
  refine ⟨(Wiener.proj_norm ..).trans hf,proj_embed s.lo _,mem_zero _,
    by rw [size_zero]; exact (radius_pos s.Kpos).le,fun i => by simp,?_⟩
  rw [Relative.IsChart,Relative.prefixLift,Wiener.proj_idem,zero_add]
  exact compose_zero (by positivity : 0 ≤ (1/32:ℝ)/K) hu.mem

theorem StageR.edge (s : StageR h C t j K L) (x : Link ω t K L f ξ) :
    budgetEdge ω L ξ ≤ limit (h.P (j+1)) t := by
  let p := (h.P (j+1):ℝ)
  have hp : 0 < p := s.valid.hp
  let Γ := High.gamma p t
  have hΓ : 0 ≤ Γ := s.valid.hΓ
  let Q := fun y a : ℝ => ∃ ζ, Link ω t K L (partialInput K f y) ζ ∧ budgetEdge ω L ζ = a
  have h₁ : Q 1 (budgetEdge ω L ξ) := ⟨ξ,by rw [part_one]; exact x,rfl⟩
  have h₀ : Q 0 0 := by
    refine ⟨0,by rw [part_zero]; exact s.start x.low,?_⟩
    have he : Flow.edge ω 0 = 0 := by funext i; simp [Flow.edge,translate]
    rw [budgetEdge,he,size_zero]
  let d := 2*(movement*p^2*Γ)
  have hd : 0 ≤ d := by unfold d; have := movement_pos; positivity
  refine continue_bound (limit_pos hp s.ht) hd h₀ ?_ ?_ h₁
  · intro y hy
    obtain ⟨ζ,hζ⟩ := s.new ((part_norm K f hy).trans x.low) (part_high s.lo x.finite y)
    exact ⟨_,ζ,hζ,rfl⟩
  intro y z a b _ hyz _ hya hzb
  obtain ⟨η,ha,rfl⟩ := hya
  obtain ⟨ζ,hb,rfl⟩ := hzb
  have hs : proj K (partialInput K f z) = proj K (partialInput K f y) := by rw [part_low,part_low]
  have haway := away_sub hs s.Kl
  have hc := part_step K hp x.low hyz
  have htriangle := edge_triangleR s hb ha
  constructor
  · have hm := movement_pos
    refine htriangle.trans (add_le_add_left ((s.rough hb ha hs s.Hpos haway).trans ?_) _)
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc (by positivity))
      (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by dsimp [d,Γ,p]; ring)
  intro hya hzb
  have hm := costEdge_pos
  refine htriangle.trans (add_le_add_left ((s.check hb ha hs s.Hpos haway hzb hya).1.trans ?_) _)
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans_eq
    (by dsimp [limit,costEdge,p]; ring)

theorem StageR.compare (s : StageR h C t j K L) (x : Link ω t K L f ξ)
    (y : Link ω t K L g ζ) (he : proj K f = proj K g)
    (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let u := Relative.prefixLift ω f K
    size (radius L) (Flow.edge ω ξ-Flow.edge ω ζ) ≤ costEdge*(h.P (j+1):ℝ)*unitStep S f g ∧
    ∀ z ∈ tube (radius L), ‖eval (source ω u ξ-source ω u ζ) z‖ ≤ costSource*unitStep S f g := by
  have ht := limit_pos s.valid.hp s.ht
  exact s.check x y he hs ha ((s.edge x).trans (by linarith)) ((s.edge y).trans (by linarith))

end KAM.III.Flow
