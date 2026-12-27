import KAM.Supplement.WideTail
import KAM.III.SharpFuture
import KAM.III.SharpHigh
import KAM.III.SharpFarSum
import KAM.III.SharpSingle
import KAM.III.SharpSingleBand
import KAM.III.SharpDiscardTotal

/-! Future prefix and discarded rows at the scale of the delay bound. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem future_rowR (h : ReadyPairs hw) (j : ℕ) {i : ℕ} (hi : h.Q j ≤ i) :
    Strip.K ω r i ≤ 4*h.H*(h.Q j:ℝ)^(2-r) := by
  have hp : 0 < i := lt_of_lt_of_le (ReadyPairs.den_pos hw _) hi
  obtain ⟨l,hl,hl'⟩ := CF.bracket hw hp
  have hn : h.index j+2 ≤ l := by
    by_contra! hb
    exact hl'.not_ge ((den_mono hw (show l+1 ≤ h.index j+2 by omega)).trans hi)
  apply le_trans _ (h.tail_after_Q j l hn)
  have hu : 0 < (CF.den hw l:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  change Strip.K ω r i ≤ (CF.den hw l:ℝ)^(-r) * (CF.den hw (l+1):ℝ)^2
  rw [Strip.K,div_eq_mul_inv,← inv_pow]
  exact mul_le_mul (Real.rpow_le_rpow_of_nonpos hu (Nat.cast_le.mpr hl) (by norm_num [r]))
    (High.before_den hw hp hl') (sq_nonneg _) (by positivity)

theorem future_squareR (h : ReadyPairs hw) (j : ℕ) {i : ℕ} (hi : h.Q j ≤ i) :
    (chord ω i)⁻¹ ^ 2 ≤ 4*h.H*(h.Q j:ℝ)^(2-r)*(i:ℝ)^r := by
  have hp : 0 < (i:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (ReadyPairs.den_pos hw _) hi)
  have he := future_rowR h j hi
  rw [Strip.K,Real.rpow_neg hp.le,div_eq_mul_inv,← inv_pow,
    ← div_eq_inv_mul,div_le_iff₀ (by positivity)] at he
  exact he

theorem future_prefixR (h : ReadyPairs hw) (j : ℕ) (i : ℕ) (hi : 0 < i) :
    (chord ω i)⁻¹ ^ 2 ≤ 4*h.H*(h.Q j:ℝ)^(2-r)*(max (h.Q j:ℝ) i)^r := by
  have hq : (0:ℝ) < h.Q j := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  rcases le_or_gt (h.Q j) i with hx|hx
  · rw [max_eq_right (Nat.cast_le.mpr hx)]
    exact future_squareR h j hx
  rw [max_eq_left (Nat.cast_le.mpr hx.le),mul_assoc,← Real.rpow_add hq,
    sub_add_cancel,Real.rpow_two]
  exact (High.before_den hw hi (show i < CF.den hw (h.index j+2) from hx)).trans
    (le_mul_of_one_le_left (sq_nonneg _) (by linarith [h.H_ge]))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem high_prefixR (h : ReadyPairs hw) {j : ℕ} (hl : h.Q j ≤ 8*L) :
    ∃ m : ℝ, 0 < m ∧ PrefixMajorant ω L m r ∧ m^2 = prefactor*(h.H*volume (h.Q j) L) := by
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have ht : 0 < L := by omega
  have ht' : (0:ℝ) < L := by positivity
  have hr : 0 ≤ r := by norm_num [r]
  have HH := zero_lt_one.trans_le h.H_ge
  rw [prefactor,mul_assoc]
  apply Slow.prefix_of_point hw ht' (by unfold volume; positivity) hr
  intro i hi
  apply (future_prefixR h j i hi).trans
  have hmax : max (h.Q j:ℝ) i ≤ 8*L*(1+(i:ℝ)/L) := by
    rw [mul_assoc, mul_add,mul_one,mul_div_cancel₀ _ ht'.ne']
    exact max_le (by linarith [(show (h.Q j:ℝ) ≤ 8*L by exact_mod_cast hl),Nat.cast_nonneg (α:=ℝ) i])
      (by linarith [Nat.cast_nonneg (α:=ℝ) i])
  have hm := Real.rpow_le_rpow (by positivity) hmax hr
  rw [Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by norm_num) (by positivity)] at hm
  exact (mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (by unfold volume; ring)

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i a : ℤ}

theorem narrow_prefixR (h : ReadyPairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, |(i:ℝ)| ≤ (2*δ)*L) :
    ∑ i ∈ s, (chord ω i)⁻¹^2 ≤ spacingConstant*(8*h.H*volume (h.Q j) L*δ) := by
  have HH := zero_lt_one.trans_le h.H_ge
  let B := ⌊2*δ*L⌋₊
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have hv := volume_pos hq hl
  have hu : s ⊆ Wiener.indices B := by
    intro i hi
    rw [Wiener.mem_indices]
    apply Nat.le_floor
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
    exact hb _ hi
  refine (Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => sq_nonneg _)).trans
    (prefix_sum hw (by positivity) ?_)
  intro i hi hi'
  have ht := (Nat.cast_le (α:=ℝ) |>.mpr hi').trans (Nat.floor_le (by positivity : 0 ≤ 2*δ*L))
  have hh : max (h.Q j:ℝ) i ≤ 2*δ*L := max_le (by linarith [Nat.cast_nonneg (α:=ℝ) (h.Q j)]) ht
  have hm := Real.rpow_le_rpow (by positivity) hh (by norm_num [r] : 0 ≤ r)
  rw [Real.mul_rpow (by positivity) (by positivity)] at hm
  have hk : (2*δ)^r ≤ 2*δ := Real.rpow_le_self_of_le_one (by positivity)
    (by linarith) (by norm_num [r])
  refine (future_prefixR h j i hi).trans ?_
  have hx := hm.trans (mul_le_mul_of_nonneg_right hk (by positivity))
  exact (mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by unfold volume; ring)

theorem centeredR (h : ReadyPairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, InBand L δ i) (ha : a ∈ s)
    (hc : ∀ i ∈ s, chord ω a ≤ chord ω i) :
    ∑ i ∈ s.erase a, (chord ω i)⁻¹^2 ≤ 4*(spacingConstant*(8*h.H*volume (h.Q j) L*δ)) := by
  have hv := narrow_prefixR h j hl hd he hs ((s.erase a).image (fun i => i-a)) (by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hk
    exact (hb i (Finset.mem_erase.mp hi).2).close (hb a ha))
  rw [Finset.sum_image (by intro i _ k _ heq;exact sub_left_injective.eq_iff.mp heq)] at hv
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 4))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi
  have hp : 0 < (i:ℝ) := (hb i hi').pos hl he
  exact cheap_shift hw (by exact_mod_cast hp.ne') hne (hc _ hi')

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ} {i a : ℤ}

theorem far_sumR (h : ReadyPairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (s : Finset ℤ) (hb : ∀ i ∈ s, InBand L δ i) (ha : a ∈ s)
    (hc : ∀ i ∈ s, chord ω a ≤ chord ω i) (hF : ∀ i, ‖F i‖ ≤ 1) :
    ∑ i ∈ s.erase a, ticket ω L F i ≤ h.H*farCost*(h.Q j:ℝ)^(2-r)*δ := by
  have ht := centeredR h j hl hd he hs s hb ha hc
  have hu := mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 4*Real.pi^2*(L:ℝ)^(-r))
  rw [Finset.mul_sum] at hu
  apply (Finset.sum_le_sum (fun i _ => ticket_le (hF i))).trans
  refine hu.trans_eq ?_
  rw [← volume_cancel (Q:=h.Q j) hl,farCost]
  ring

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

variable {δ : ℝ}

theorem single_bandR (h : ReadyPairs hw) (j : ℕ) (hl : 0 < L)
    (hd : 0 < δ) (he : δ ≤ 1/16) (hs : (h.Q j:ℝ) ≤ δ*L)
    (hk : N+1 ≤ h.Q j) (hA : 0 ≤ A)
    (hb : ∀ q : ℕ, N < q → 4*Real.pi^2*Strip.K ω r q ≤ A) (hF : ∀ i, ‖F i‖ ≤ 1) :
    Retain ω L F δ (A*(1+64*δ)+h.H*farCost*(h.Q j:ℝ)^(2-r)*δ) := by
  intro s ht
  have HH := zero_lt_one.trans_le h.H_ge
  have := farCost_pos
  rcases s.eq_empty_or_nonempty with rfl|hs'
  · rw [Finset.sum_empty]; positivity
  obtain ⟨a,ha,hc⟩ := s.exists_min_image (chord ω) hs'
  have hi := ht a ha
  have hq : (h.Q j:ℝ) ≤ (a:ℝ) := hs.trans ((mul_le_mul_of_nonneg_right
    (by linarith : δ ≤ 1-δ) (Nat.cast_nonneg L)).trans hi.bounds.1)
  have hqa : h.Q j ≤ a.natAbs := by
    have hx : (h.Q j:ℤ) ≤ a := by exact_mod_cast hq
    omega
  rw [← Finset.add_sum_erase _ _ ha]
  exact add_le_add (sharp_one hl hd he hi (hF a) (hb _ (hk.trans hqa)))
    (far_sumR h j hl hd he hs s ht ha hc hF)

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem discard_sumR (h : ReadyPairs hw) (j : ℕ) (hp : 0 < P)
    {δ : ℝ} (he : δ ≤ 1/16) (hQ : h.Q j ≤ 8*L) (s : Finset ℤ)
    (hb : ∀ i ∈ s, InBand L δ i) (hF : Energy F)
    (hc : ∀ i ∈ s, (P:ℝ)^(0.04:ℝ) ≤ h.Q j*chord ω i) :
    ∑ i ∈ s, ticket ω L F i ≤ h.H*discardCost*(h.Q j:ℝ)^(2-r)*(P:ℝ)^(-0.04:ℝ) := by
  have hq : 0 < h.Q j := ReadyPairs.den_pos hw _
  have hl : 0 < L := by omega
  obtain ⟨M,_,hm,hu⟩ := high_prefixR h hQ
  have hh := band_prefix hl he hm s hb
  rw [hu] at hh
  have hx := (mul_le_of_le_one_right (sq_nonneg (h.Q j:ℝ)) (hF s)).trans (qvolume hq hQ)
  have hx' := hx.trans (le_mul_of_one_le_left (by have := volume_pos hq hl; positivity) h.H_ge)
  have hv := Finset.sum_le_sum (fun i hi => cheap_discard hp F (hc i hi))
  rw [← Finset.mul_sum, Finset.sum_add_distrib,← Finset.mul_sum] at hv
  have hz := hv.trans (mul_le_mul_of_nonneg_left (add_le_add hh hx') (by positivity))
  unfold ticket
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left hz (by positivity)).trans_eq ?_
  rw [← volume_cancel (Q:=h.Q j) hl,discardCost]
  ring

end KAM.III.Sharp
