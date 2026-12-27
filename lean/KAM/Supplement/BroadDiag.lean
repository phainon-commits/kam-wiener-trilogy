import KAM.Supplement.BroadJets
import KAM.Supplement.DelayedConvergents
import KAM.III.PairRanges
import KAM.III.PairSecond
import KAM.III.SharpScore
import KAM.III.SharpNearBill
import KAM.III.SharpFarBudget
import KAM.III.SharpWeight
import KAM.III.SharpAligned
import KAM.III.SharpDiagonal
import KAM.III.SharpPaidRow
import KAM.III.SharpDiagTotal

/-! The gain profile, diagonal and resonant packet costs for a bounded delay. -/
noncomputable section
namespace KAM.III.ReadyPairs
open KAM.I KAM.II

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

def secondProfile (j : ℕ) (k : ℝ) : ℝ :=
  max ((h.Q j:ℝ)^(2-r)) (gain r (h.P j) (h.Q j) k)

end KAM.III.ReadyPairs

namespace KAM.III.ReadyPairs
open KAM.I KAM.II

variable {ω : ℝ} {hw : Irrational ω} (h : ReadyPairs hw)

theorem crossing_gain (j : ℕ) :
    gain r (h.P j) (h.Q j) (kStar (h.P j)) ≤ (2:ℝ)^r*(h.Q j:ℝ)^(2-r) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  have hp : 0 < p := Nat.cast_pos.mpr (den_pos hw _)
  have hq : 0 < q := Nat.cast_pos.mpr (den_pos hw _)
  have hr : 0 ≤ r := by norm_num [r]
  have hc : (q / p^(1.72:ℝ))^r ≤ (2:ℝ)^r :=
    Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by positivity)).2 (h.Q_bounds j).2) hr
  change gain r p q (kStar p) ≤ _
  refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hq.le _))
  unfold gain kStar
  rw [← Real.rpow_mul hp.le,alpha_eq,Real.div_rpow hq.le (Real.rpow_nonneg hp.le _),
    ← Real.rpow_mul hp.le]
  have hE : (2+1.72*r)/(r+2)*(-r-2) = -2-1.72*r := by norm_num [r]
  rw [hE,show -2-1.72*r = -(2:ℝ)+(-(1.72*r)) by ring,
    Real.rpow_add hp,Real.rpow_neg hp.le,Real.rpow_two,Real.rpow_neg hp.le,
    div_eq_mul_inv,show (q^r*(p^(1.72*r))⁻¹)*q^(2-r) =
      (q^r*q^(2-r))*(p^(1.72*r))⁻¹ by ring,← Real.rpow_add hq,
    show r+(2-r)=2 by ring,Real.rpow_two,mul_pow]
  field_simp [hp.ne']

end KAM.III.ReadyPairs

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}
open ReadyPairs

theorem score_with_errorR (h : ReadyPairs hw) (j : ℕ) {k L C : ℝ} (hk : 0 < k) (hL : k ≤ L) (hC : 0 ≤ C) :
    gain r (h.P j) (h.Q j) L * (1+C*(1+L/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) ≤
      h.secondProfile j k*(1+(C*(2+(2:ℝ)^r))*(h.P j:ℝ)^(-c₀)) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  let x := kStar p
  let Z := h.secondProfile j k
  have hp₁ : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp := zero_lt_one.trans_le hp₁
  have hx := kStar_pos hp
  have hl := hk.trans_le hL
  have hg : gain r p q L ≤ Z :=
    (gain_mono hk hL (by norm_num [r]) p q).trans (le_max_right _ _)
  have hgn : 0 ≤ gain r p q L := by unfold gain; positivity
  have hZ : 0 ≤ Z := hgn.trans hg
  have hLin : gain r p q L*(L/x) ≤ (1+(2:ℝ)^r)*Z := by
    by_cases hLx : L ≤ x
    · exact (mul_le_of_le_one_right hgn ((div_le_one₀ hx).2 hLx)).trans
        (hg.trans (le_mul_of_one_le_left hZ (le_add_of_nonneg_right (by positivity))))
    have hneg : -r-1 ≤ 0 := by norm_num [r]
    have hD := Real.rpow_le_rpow_of_nonpos hx (le_of_not_ge hLx) hneg
    have hM (v : ℝ) (hv : 0 < v) : gain r p q v*(v/x) =
        ((p*q)^2/x)*v^(-r-1) := by
      unfold gain
      have hh : v^(-r-2)*v = v^(-r-1) := by
        calc
          _ = v^(-r-2)*v^(1:ℝ) := by rw [Real.rpow_one]
          _ = _ := by rw [← Real.rpow_add hv]; congr 1; ring
      rw [← hh]
      ring
    rw [hM L hl]
    refine (mul_le_mul_of_nonneg_left hD (by positivity)).trans ?_
    rw [← hM x hx,div_self hx.ne',mul_one]
    exact (h.crossing_gain j).trans
      ((mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity : (0:ℝ)≤2^r)).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by norm_num : (0:ℝ)≤1)) hZ))
  have he := add_le_add hg hLin
  have hh := mul_le_mul_of_nonneg_left he (show 0 ≤ C*p^(-c₀) by positivity)
  change gain r p q L*(1+C*(1+L/x)*p^(-c₀)) ≤ Z*(1+(C*(2+2^r))*p^(-c₀))
  linarith only [hg,hh]

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem small_spillR (h : ReadyPairs hw) (j : ℕ) (hL : (L:ℝ) ≤ lStar (h.P j)) :
    (L:ℝ)/(h.Q j)*rowBudget (h.P j) L ≤ nearPrice*(h.P j:ℝ)^(-c₀) := by
  let p : ℝ := h.P j
  let q : ℝ := h.Q j
  have hp : 1 ≤ p := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hp' := zero_lt_one.trans_le hp
  have hq : 0 < q := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hq' : p^(1.72:ℝ)/2 ≤ q := (h.Q_bounds j).1
  have hc := Central.packet_pos
  have hm : rowBudget (h.P j) L ≤ Central.packetConstant*p^(0.0052:ℝ) :=
    Central.packet_scale hp hL
  have hu : (L:ℝ)/q ≤ p^(alpha+0.0008)/(p^(1.72:ℝ)/2) := by
    rw [← SparsePairs.lStar_rpow p hp']
    exact (div_le_div_of_nonneg_right hL hq.le).trans
      (div_le_div_of_nonneg_left (lStar_pos hp').le (by positivity) hq')
  refine (mul_le_mul hu hm (rowBudget_pos _ _).le (by positivity)).trans ?_
  calc
    _ = nearPrice*p^(alpha+0.0008-1.72+0.0052) := by
      rw [Real.rpow_add hp' (alpha+0.0008-1.72) 0.0052,Real.rpow_sub hp']
      unfold nearPrice
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hp (by norm_num [alpha,c₀])) nearPrice_pos.le

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem far_packetR (h : ReadyPairs hw) (j : ℕ) (hL : lStar (h.P j) ≤ (L:ℝ)) :
    gain r (h.P j) (h.Q j) L*rowBudget (h.P j) L ≤
      distantCost*(h.Q j:ℝ)^(2-r)*(h.P j:ℝ)^(-c₀) := by
  have hp : 1 ≤ (h.P j:ℝ) := Nat.one_le_cast.mpr (ReadyPairs.den_pos hw _)
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hv := further_score hp hq (h.Q_bounds j).2 hL
  have hx := packet_big hp hL
  let p : ℝ := h.P j
  let Z := Real.sqrt (L*(4*p^(0.495:ℝ)))/p
  have hy : Real.sqrt (L*(Bands.D 2*p^(0.495:ℝ)))/p ≤ Real.sqrt (Bands.D 2)*Z := by
    unfold Z
    rw [← mul_div_assoc,← Real.sqrt_mul (Bands.D_pos _).le]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Real.sqrt_le_sqrt
    have hc := Bands.D_pos 2
    linarith only [show 0 ≤ (L:ℝ)*(Bands.D 2*p^(0.495:ℝ)) by positivity]
  have he : rowBudget (h.P j) L ≤ Central.packetConstant*Z := by
    apply (mul_le_mul_of_nonneg_left (add_le_add hx hy) Packet.residueConst_pos.le).trans_eq
    unfold Central.packetConstant Z p
    ring
  apply (mul_le_mul_of_nonneg_left he (show 0 ≤ gain r (h.P j) (h.Q j) L by unfold gain; positivity)).trans
  rw [mul_left_comm]
  exact (mul_le_mul_of_nonneg_left hv Central.packet_pos.le).trans_eq (by unfold distantCost; ring)

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem weighted_massR (h : ReadyPairs hw) (j : ℕ) {S : ℝ}
    (hN : N < L) (hQ : 8*L < h.Q j) (ha : 0 ≤ A)
    (hm : S ≤ rowBudget (h.P j) L)
    (hc : (L:ℝ) ≤ lStar (h.P j) →
      S ≤ 1+A*(1+(L:ℝ)/kStar (h.P j))*(h.P j:ℝ)^(-c₀)) :
    let G := gain r (h.P j) (h.Q j) L
    let Z := h.secondProfile j ((N:ℝ)+1)
    let e := (h.P j:ℝ)^(-c₀)
    G ≤ Z ∧ G*S ≤ Z*(1+massCost A*e) ∧
      G*((L:ℝ)/(h.Q j)*rowBudget (h.P j) L) ≤ Z*(spillCost*e) := by
  let G := gain r (h.P j) (h.Q j) L
  let Z := h.secondProfile j ((N:ℝ)+1)
  let e := (h.P j:ℝ)^(-c₀)
  have hp := Nat.zero_lt_of_lt hN
  have hk : (N:ℝ)+1 ≤ L := by exact_mod_cast hN
  have hg : 0 ≤ G := by unfold G gain; positivity
  have he : 0 ≤ e := by unfold e; positivity
  have hgz : G ≤ Z := (gain_mono (first_pos N) hk (by norm_num [r]) (h.P j) (h.Q j)).trans
    (le_max_right _ _)
  have hz := hg.trans hgz
  have hd := distantCost_pos
  have hn := nearPrice_pos
  refine ⟨hgz,?_⟩
  rcases le_total (L:ℝ) (lStar (h.P j)) with hl|hl
  · constructor
    · refine (mul_le_mul_of_nonneg_left (hc hl) hg).trans
        ((score_with_errorR h j (first_pos N) hk ha).trans ?_)
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_right hd.le) he)) hz
    · exact mul_le_mul hgz ((small_spillR h j hl).trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hd.le) he))
        (mul_nonneg (by positivity) (rowBudget_pos _ _).le) hz
  have hb : G*rowBudget (h.P j) L ≤ Z*(distantCost*e) := by
    apply (far_packetR h j hl).trans
    have hy : (h.Q j:ℝ)^(2-r) ≤ Z := le_max_left _ _
    rw [mul_comm distantCost, mul_assoc]
    exact mul_le_mul_of_nonneg_right hy (mul_nonneg hd.le he)
  have hx : (L:ℝ)/(h.Q j) ≤ 1 :=
    (div_le_one₀ (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _))).mpr
      (Nat.cast_le.mpr (by omega))
  constructor
  · exact (mul_le_mul_of_nonneg_left hm hg).trans (hb.trans (mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (by positivity : 0 ≤ A*(2+2^r))) he).trans (le_add_of_nonneg_left zero_le_one)) hz))
  · exact (mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (rowBudget_pos _ _).le hx) hg).trans
      (hb.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (le_add_of_nonneg_left hn.le) he) hz))

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem aligned_inverseR (h : ReadyPairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    {i : ℤ} (hi : 0 < i) (hd : (h.P j:ℤ) ∣ i)
    (hiQ : (i:ℝ) ≤ (h.Q j:ℝ)/2) :
    4*Real.pi^2*((chord ω i)⁻¹)^2 ≤
      ((h.P j:ℝ)*h.Q j/(i:ℝ))^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ)) := by
  lift i to ℕ using hi.le
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  obtain ⟨n,hn⟩ := Int.natCast_dvd_natCast.mp hd
  have hn' : 0 < n := by
    by_contra! hh
    rw [Nat.eq_zero_of_le_zero hh,mul_zero] at hn
    omega
  rw [Int.cast_natCast] at hiQ ⊢
  have hq : 0 < (h.Q j:ℝ) := Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)
  have hv := factor_sq (by linarith : 1 ≤ (h.P j:ℝ)) hq (by positivity) hs
    (h.sparse_cluster_small_errors j).1 rfl
  have ha := Profile.low_aligned_row hw (CF.pair hw (h.index j+1)) hP
    (hn.trans (Nat.mul_comm _ _)) hn' hiQ
  have hg := ha.trans (mul_le_mul_of_nonneg_left hv (by unfold gain; positivity))
  change 4*Real.pi^2*Strip.K ω r i ≤ gain r (h.P j) (h.Q j) i * _ at hg
  rw [Strip.K,gain,div_eq_mul_inv,← inv_pow,Real.rpow_sub hi' (-r) 2,Real.rpow_two] at hg
  apply le_of_mul_le_mul_left _ (Real.rpow_pos_of_pos hi' (-r))
  rw [div_pow]
  refine le_trans ?_ (hg.trans ?_) <;> apply le_of_eq <;> ring

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem diagonal_rowR (h : ReadyPairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u))
    (hL : 0 < L) (hQ : 8*L < h.Q j) {i : ℤ} (hi : selected (h.P j) L i) :
    4*Real.pi^2*‖diagonal ω (h.P j) L (source L u) true i‖ ≤
      (centralScale (h.P j) (h.Q j) L)^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((L:ℝ)/i*‖carrier (L:ℤ) u i‖) := by
  have hl : (0:ℝ) < L := by positivity
  have hq : 8*(L:ℝ) < h.Q j := by exact_mod_cast hQ
  have hip : 0 < (i:ℝ) := by linarith [(abs_le.mp hi.1).1]
  have hip' : 0 < i := by exact_mod_cast hip
  have hiq : (i:ℝ) ≤ (h.Q j:ℝ)/2 := by linarith [(abs_le.mp hi.1).2]
  have he := aligned_inverseR h j hP hs hip' hi.2 hiq
  have hret : retain true (h.P j) L i := ⟨hi.1,fun _ => hi.2⟩
  rw [diagonal_formula,if_pos hret,norm_mul,norm_neg,norm_inv,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← inv_pow,← mul_assoc]
  refine (mul_le_mul_of_nonneg_right he (norm_nonneg _)).trans_eq ?_
  rw [derivative_ratio hρ hu hd hL hip']
  unfold centralScale
  field_simp

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem diagonal_paidR (h : ReadyPairs hw) (j : ℕ)
    (hP : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024)
    (hρ : 0 < ρ) (hu : Mem ρ u) (hd : Mem ρ (D u)) (hL : 0 < L) (hQ : 8*L < h.Q j)
    {δ E : ℝ} (hδ : 0 < δ) (he : 0 ≤ E)
    (hf : ∀ i : ℤ, δ*L ≤ |(i:ℝ)-L| → ‖carrier (L:ℤ) u i‖ ≤ E) (i : ℤ) :
    4*Real.pi^2*‖diagonal ω (h.P j) L (source L u) true i‖ ≤
      (centralScale (h.P j) (h.Q j) L)^2*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((1+2*δ)*pick (h.P j) L (carrier (L:ℤ) u) i+2*E) := by
  by_cases hi : selected (h.P j) L i
  · rw [pick,if_pos hi]
    exact (diagonal_rowR h j hP hs hρ hu hd hL hQ hi).trans
      (mul_le_mul_of_nonneg_left (row_recenter hδ he hL hf hi) (by positivity))
  have hr : ¬ retain true (h.P j) L i := fun hh => hi ⟨hh.1,hh.2 rfl⟩
  rw [diagonal_formula,if_neg hr,norm_zero,mul_zero,pick,if_neg hi,mul_zero,zero_add]
  positivity

end KAM.III.Sharp

namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

theorem sharp_diagonalR (h : ReadyPairs hw) (reg : Shell.Regime ω 2 h.γ C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : exposure h f ≤ 1) (he : proj L f = f)
    (hP : h.P j ≤ N+1) (hN : N < L) (hQ : 8*L < h.Q j)
    (hbig : 2 ≤ (h.P j:ℝ)) (hs : (h.P j:ℝ)^(-0.01:ℝ) ≤ 1/1024) :
    let u := axis ω r 0 f
    let S := projectedMass (h.P j) L (carrier (L:ℤ) u)
    let δ := widthCost (h.P j) (exposure h f)
    4*Real.pi^2*charge r 0 L (diagonal ω (h.P j) L (source L u) true) ≤
      gain r (h.P j) (h.Q j) L*(1+21*(h.P j:ℝ)^(-0.01:ℝ))*
        ((1+2*δ)*S+diagBill*(h.P j:ℝ)^(-0.504:ℝ)) := by
  have hl := Nat.zero_lt_of_lt hN
  have hp : 0 < h.P j := ReadyPairs.den_pos hw _
  have hl' : (0:ℝ) < L := by positivity
  have hρ : 0 < (1/32:ℝ)/L := by positivity
  have hu := (finite_prefix reg hw h.data.out hl hf he).1
  have ha := narrow_slopeR h reg hf ht he hp hP hN
  have hb := wide_secondR h reg hf ht he (by omega : L ≤ h.Q j)
  obtain ⟨hc,hc'⟩ := hb.1.restrict (by unfold wide; positivity : 0 ≤ wide L)
  have hδ := width_pos hp (exposure_nn h f)
  have hrow := outside_row hl hδ hρ hu.mem hu.deriv (Jet.unpack_real _ _).2 ha hc (hc'.trans hb.2)
  have hpos := Bands.D_pos 2
  have hd := diagonal_paidR h j hbig hs hρ hu.mem hu.deriv hl hQ hδ
    (by positivity : 0 ≤ 8*(Bands.D 2*(h.P j:ℝ)^(0.495:ℝ))/(widthCost (h.P j) (exposure h f)^2*L)) hrow
  have hv := paid_sum hp (hP.trans hN) (by positivity) (by positivity) hd
  rw [← mul_assoc ((L:ℝ)^(-r)),normalized_gain _ _ hl] at hv
  exact hv.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (outside_bill hp (exposure_nn h f) hl')) (mul_nonneg
      (gain_pos (Nat.cast_pos.mpr hp) (Nat.cast_pos.mpr (ReadyPairs.den_pos hw _)) hl' r).le
      (by positivity)))

end KAM.III.Sharp
