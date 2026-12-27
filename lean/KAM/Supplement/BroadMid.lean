import KAM.Supplement.BroadJets
import KAM.Supplement.BroadHigh
import KAM.Supplement.DelayedConvergents
import KAM.III.SharpApprox
import KAM.III.SharpHighColumn
import KAM.III.SharpLabelScale
import KAM.III.SharpLabel
import KAM.III.SharpFocus
import KAM.III.SharpMid
import KAM.III.SharpMiddleColumn

/-! High columns and the isolated resonant cluster on the retained sequence. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem test_columnR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hl : 0 < L)
    (hm : 0 < M) (hp : PrefixMajorant ω L M r)
    {a : ℤ → ℝ} (ha : ∀ i, 0 ≤ a i) (ha' : ∀ i, a (-i) = a i)
    (hA : 0 ≤ A) (hb : ∀ i, a i ≤ A) {G : ℝ}
    (hg : Bound a (flat ω (carrier (L:ℤ) (axis ω r 0 f))) G) (z : ℂ) (hz : ‖z‖ = 1) :
    let u := axis ω r 0 f
    Bound a (Jet.unpack 0 (column ω r 0 f (cosine L z hz)))
      ((L:ℝ)^(-r)*(G+A*(flattenCost*M^2*size (wide L) (D u)))) := by
  let u := axis ω r 0 f
  have hl' : 1 ≤ (L:ℝ) := Nat.one_le_cast.mpr hl
  have hl₀ := zero_lt_one.trans_le hl'
  have hρ : 0 < wide L := by unfold wide; positivity
  have hw₀ : wide L ≤ (1/64:ℝ)/L := div_le_div_of_nonneg_right (by norm_num) hl₀.le
  have hu := shrink_solution (finite_prefix reg hw h.data.out hl hf he).1
    (show (1/64:ℝ)/L ≤ (1/32:ℝ)/L from div_le_div_of_nonneg_right (by norm_num) hl₀.le)
  obtain ⟨b,hb₀,_,hbe,hbn,_⟩ := slope_reciprocal_small ω (hρ.le.trans hw₀) hu.deriv hu.small
  have hv := shrink_solution hu hw₀
  obtain ⟨c,hc,hc',hce,hcn,hcd⟩ := slope_reciprocal_small ω hρ.le hv.deriv hv.small
  have heq := same_inverse hv.deriv hρ.le (hb₀.restrict hw₀).1 hc hbe hce
  subst c
  have hp₀ := polar_actual h.data reg hl hf he hb₀ hbe hbn
  let σ := (1/512:ℝ)/L
  have hσ : 0 < σ := by unfold σ; positivity
  have hh : 2*σ < wide L := by
    unfold σ wide
    rw [← mul_div_assoc]
    exact div_lt_div_of_pos_right (by norm_num) hl₀
  have hw₁ : wide L ≤ 1 := (div_le_iff₀ hl₀).mpr (by linarith)
  have hi : SingleCost ω σ (prefixSingleFactor r (1/512)*M) := hp.singleCost hw hl' hm (by norm_num [r]) (by norm_num : (0:ℝ) < 1/512)
  have ht := flat_error reg hσ hh hw₁ hi (mem_carrier hv.mem hρ.le (L:ℤ))
    (carrier_sup hv (Jet.unpack_real _ _).2 hl (wide_height L)) hv.deriv hv.small hc hc' hcn hcd
  have hx := from_strip (by linarith : 0 ≤ wide L-σ-σ) ht.1 ht.2 hA hb
  have hy := hx.plus hg ha
  rw [sub_add_cancel] at hy
  exact (polar_bound ha ha' hp₀ hy z hz).mono (by unfold flattenCost; exact le_of_eq (by ring))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem high_columnR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : h.Q j ≤ 8*L)
    {G : ℝ} (hg : Retain ω L (carrier (L:ℤ) (axis ω r 0 f))
      (widthCost (h.P j) (exposure h f)) G) (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      G+h.H*omitCost*(h.Q j:ℝ)^(2-r)*((exposure h f)+error (h.P j)) := by
  let x := (exposure h f)+error (h.P j)
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have hl := Nat.zero_lt_of_lt hN
  obtain ⟨M,hm,hb,hm'⟩ := high_prefixR h hQ
  have hh := retain_sumR h reg hf ht he hp hP hN hb hg
  have hu := unpack_bound (test_columnR h reg hf he hl hm hb (fun _ => zero_le_one)
    (fun _ => rfl) zero_le_one (fun _ => le_rfl) hh z hz)
  have ha : (h.P j:ℝ)^(-0.0045:ℝ) ≤ x := (save hp (by norm_num [c₀])).trans
    (le_add_of_nonneg_left (exposure_nn h f))
  have hd := Bands.D_pos 1
  have he' := (wide_slopeR h reg hf ht he hp hP hN).2.trans (mul_le_mul_of_nonneg_left
    (add_le_add (le_refl (exposure h f)) (save hp (by norm_num [c₀]))) hd.le)
  have := flattenCost_pos
  have := spare_pos
  have := decayFactor_pos
  obtain hh' := mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha spare_pos.le)
      (by positivity : 0 ≤ M^2*decayFactor))
    (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ flattenCost*M^2)))
    (by positivity : 0 ≤ 4*Real.pi^2*(L:ℝ)^(-r))
  rw [one_mul] at hu
  apply (mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ 4*Real.pi^2)).trans
  rw [← mul_assoc,add_assoc,mul_add,mul_div_cancel₀ _ (by positivity : 4*Real.pi^2*(L:ℝ)^(-r) ≠ 0)]
  apply add_le_add le_rfl
  refine hh'.trans_eq ?_
  rw [hm',← volume_cancel (Q:=h.Q j) hl]
  unfold omitCost x
  ring

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open Profile

theorem scale_roomR (h : ReadyPairs hw) (j : ℕ)
    (hx : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024) :
    Room (CF.pair hw (h.index j+1)) ((h.P j:ℝ)^(0.04:ℝ)) ((h.P j:ℝ)^(-0.01:ℝ)) := by
  let P : ℝ := h.P j
  let Q : ℝ := h.Q j
  let U : ℝ := h.U (j+1)
  have hp : 1 ≤ P := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < Q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hu : 0 < U := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hQ : P^(1.72:ℝ)/2 ≤ Q := (h.Q_bounds j).1
  refine ⟨Real.one_le_rpow hp (by norm_num),Real.rpow_pos_of_pos hp' _,hx,?_,?_⟩
  · change 8*P*P^(0.04:ℝ) ≤ Q*P^(-0.01:ℝ)
    apply le_trans _ (mul_le_mul_of_nonneg_right hQ (by positivity))
    have ht := (Real.rpow_le_rpow_of_exponent_le hp (by norm_num : (-0.67:ℝ) ≤ -0.01)).trans hx
    have hn : P*P^(0.04:ℝ) = P^(1.72:ℝ)*P^(-0.01:ℝ)*P^(-0.67:ℝ) := by
      rw [← Real.rpow_add hp',← Real.rpow_add hp',mul_comm P,← Real.rpow_add_one hp'.ne']
      norm_num
    rw [mul_assoc,hn]
    have hm := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ P^(1.72:ℝ)*P^(-0.01:ℝ))
    linarith only [hm,mul_nonneg (Real.rpow_nonneg hp'.le (1.72:ℝ))
      (Real.rpow_nonneg hp'.le (-0.01:ℝ))]
  have hθ := h.forward_golden_error j
  have hd : Q^2 ≤ U := h.delayed_Q_squared j
  have h₁ : Q/U ≤ 1/Q := by
    refine (div_le_div_of_nonneg_left hq.le (sq_pos_of_pos hq) hd).trans_eq ?_
    field_simp
  have h₂ := pow_le_pow_left₀ (div_nonneg hq.le hu.le) h₁ 2
  apply hθ.trans
  change 4*(Q/U)^2 ≤ 4/Q^2
  exact (mul_le_mul_of_nonneg_left h₂ (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by rw [div_pow,one_pow,mul_one_div])

variable {u : CF.Pair ω} {Y x : ℝ}

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open Profile

theorem label_existsR (h : ReadyPairs hw) (j : ℕ) {δ : ℝ} (F : Strip.Seq)
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hQ : h.Q j ≤ 8*L) (hl : (L:ℝ) ≤ (h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ))
    (i : ℤ) (hi : InBand L δ i) (hd : h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ)) :
    ∃ a l, Label ω (h.P j) (h.Q j) L δ F i a l := by
  let v := CF.pair hw (h.index j+1)
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have ht : 0 < L := by omega
  have hr := scale_roomR h j hs
  obtain ⟨⟨a,l⟩,⟨ha,hn⟩,_⟩ := cluster_labels v i (round ((i:ℝ)*ω))
  have h₁ : (h.Q j:ℝ)/10 ≤ (i:ℝ) := by
    have hx : (h.Q j:ℝ) ≤ 8*L := by exact_mod_cast hQ
    linarith only [hx,hi.bounds.1,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
      Nat.cast_nonneg (α:=ℝ) L]
  have h₂ : (i:ℝ) ≤ 2*(h.Q j:ℝ)*(h.P j:ℝ)^(0.04:ℝ) := by
    have hu := hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (Nat.one_le_cast.mpr hp) (by norm_num : (0.01:ℝ) ≤ 0.04)) (by positivity))
    linarith only [hu,hi.bounds.2,mul_le_mul_of_nonneg_right he (Nat.cast_nonneg L),
      Nat.cast_nonneg (α:=ℝ) L]
  have hv := hr.linear_error ha hn hd
  obtain ⟨ha₀,ha',_,hb⟩ := hr.label_size ha h₁ h₂ hv
  lift a to ℕ using ha₀.le
  have ha₁ : 0 < a := by change 0 < (a:ℤ) at ha₀; omega
  rw [Int.cast_natCast] at ha' hb
  have h₃ := hr.inverse ha₁ ha' ha hn hd
  exact ⟨a,l,hi,ha₁,ha,hb.trans (mul_le_mul_of_nonneg_right hδ (by positivity)),
    cluster_ticket ht hq ha₁ (hr.pos.trans_le hδ) he hQ hr.pos hδ hi hb h₃ F⟩

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open Profile

variable {δ : ℝ} {a : ℤ → ℕ} {l : ℤ → ℤ} {s : Finset ℤ}

theorem cluster_bandR (h : ReadyPairs hw) (j : ℕ) (s : Finset ℤ)
    (hF : Energy F) {δ : ℝ}
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hQ : h.Q j ≤ 8*L) (hl : (L:ℝ) ≤ (h.Q j:ℝ)*(h.P j:ℝ)^(0.01:ℝ))
    (hb : ∀ i ∈ s, InBand L δ i)
    (hc : ∀ i ∈ s, h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ))
    (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L δ → ∀ b : Finset ℤ,
      ∑ k ∈ b, w k*‖F ((h.Q j:ℤ)+k*(h.P j:ℤ))‖ ≤ A) :
    ∑ i ∈ s, ticket ω L F i ≤ (h.Q j:ℝ)^(2-r)*(1+2000*δ)*A := by
  have hd := (scale_roomR h j hs).pos.trans_le hδ
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have hz (i : ℤ) (hi : i ∈ s) := label_existsR h j F hs hδ he hQ hl i (hb i hi) (hc i hi)
  choose! a l ha using hz
  by_cases hf : Focus (h.Q j) L δ
  · exact first_band hd ha (fun i hi => first_of_focus hq he hf (ha i hi)) (hg hf)
  have hh : ∀ i ∈ s, 2 ≤ a i := by
    intro i hi
    have hu := ha i hi
    have hv := hu.pos
    by_contra! hx
    rw [show a i = 1 by omega] at hu
    exact hf (focus_of_first hd he hu)
  exact (higher_band hd hF ha hh).trans (mul_le_mul_of_nonneg_left hA (by positivity))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open Profile

theorem middle_bandR (h : ReadyPairs hw) (j : ℕ) (hF : Energy F) {δ : ℝ}
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : (h.P j:ℝ)^(-0.01:ℝ) ≤ δ) (he : δ ≤ 1/16)
    (hm : Middle (h.P j) (h.Q j) L) (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L δ → ProfileBound (h.P j) (h.Q j) F A) :
    Retain ω L F δ ((h.Q j:ℝ)^(2-r)*(1+2000*δ)*A+
      h.H*discardCost*(h.Q j:ℝ)^(2-r)*(h.P j:ℝ)^(-0.04:ℝ)) := by
  classical
  intro s hb
  let p := fun i : ℤ => h.Q j*chord ω i ≤ (h.P j:ℝ)^(0.04:ℝ)
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  exact add_le_add
    (cluster_bandR h j _ hF hs hδ he hm.1 hm.2 (fun i hi => hb i (Finset.mem_filter.mp hi).1)
      (fun _ hi => (Finset.mem_filter.mp hi).2) hA hg)
    (discard_sumR h j (ReadyPairs.den_pos hw _) he hm.1 _
      (fun i hi => hb i (Finset.mem_filter.mp hi).1) hF
      (fun _ hi => le_of_not_ge (Finset.mem_filter.mp hi).2))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open Profile

theorem middle_columnR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hm : Middle (h.P j) (h.Q j) L)
    (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hδ : widthCost (h.P j) (exposure h f) ≤ 1/16) (hA : 3 ≤ A)
    (hg : Focus (h.Q j) L (widthCost (h.P j) (exposure h f)) →
      ProfileBound (h.P j) (h.Q j) (carrier (L:ℤ) (axis ω r 0 f)) A)
    (z : ℂ) (hz : ‖z‖ = 1) :
    4*Real.pi^2*‖column ω r 0 f (cosine L z hz)‖ ≤
      (h.Q j:ℝ)^(2-r)*A*(1+2000*widthCost (h.P j) (exposure h f))+
      h.H*middleCost*(h.Q j:ℝ)^(2-r)*((exposure h f)+error (h.P j)) := by
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have hl := Nat.zero_lt_of_lt hN
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have hw' := carrier_energy hu.mem (Jet.unpack_real _ _).2 (by positivity) L
  have hh := middle_bandR h j hw' hs (width_lower hp (exposure_nn h f)) hδ hm hA hg
  apply (high_columnR h reg hf ht he hP hN hm.1 hh z hz).trans
  have hd : (h.P j:ℝ)^(-0.04:ℝ) ≤ (exposure h f)+error (h.P j) :=
    (save hp (by norm_num [c₀])).trans (le_add_of_nonneg_left (exposure_nn h f))
  have hd' := mul_le_mul_of_nonneg_left hd
    (mul_nonneg (mul_nonneg (zero_le_one.trans h.H_ge) discardCost_pos.le) (by positivity : 0 ≤ (h.Q j:ℝ)^(2-r)))
  unfold middleCost
  linarith only [hd']

end KAM.III.Sharp
