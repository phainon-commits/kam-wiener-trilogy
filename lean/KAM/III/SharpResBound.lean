import KAM.III.SharpResInverse
import KAM.III.SharpPayment

/-! Sharp pricing, including the total derivative error on a unit input. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile
variable {h : SparsePairs hw}

def resPrice (P Q : ℕ) (A : ℝ) := unitScale P Q/(4*Real.pi^2)*(1+A*decay P)

theorem resPrice_nn (hp : 0 < P) (hq : 0 < Q) (ha : 0 ≤ A) : 0 ≤ resPrice P Q A := by
  have := unitScale_pos hp hq
  have := decay_pos hp
  unfold resPrice
  positivity

theorem priced_total (hp : 0 < P) (F : Strip.Seq) (s : Finset ℤ) :
    ∑ i ∈ s, priced P i*‖F i‖ ≤
      ∑ n ∈ resonantBand (depth P), Wiener.weight Profile.s n*‖F (n*P)‖ := by
  have he : ∑ i ∈ s, priced P i*‖F i‖ =
      ∑ i ∈ s ∩ rows P, priced P i*‖F i‖ := by
    symm
    apply Finset.sum_subset Finset.inter_subset_left
    intro i hi hi'
    have hh : i ∉ rows P := fun ha => hi' (Finset.mem_inter.mpr ⟨hi,ha⟩)
    rw [priced,if_neg hh,zero_mul]
  rw [he]
  apply (Finset.sum_le_sum_of_subset_of_nonneg
    (show s ∩ rows P ⊆ rows P from Finset.inter_subset_right)
    (f:=fun i => priced P i*‖F i‖)
    (fun i _ _ => mul_nonneg (priced_nn _ _) (norm_nonneg _))).trans_eq
  rw [rows,Finset.sum_image (inj_rows hp).injOn]
  exact Finset.sum_congr rfl (fun n hn => by rw [priced_eq hp hn])

theorem Stages.res_flat (a : Stages h j) (hl : 0 < L)
    (hF : (∑ n ∈ resonantBand (depth (h.P j)), (|(n:ℝ)*(h.P j:ℝ)|/L)^r *
      ‖F (n*(h.P j:ℤ))‖) ≤ 1+resCharge*decay (h.P j)) :
    Bound (priced (h.P j)) (flat ω F)
      (resPrice (h.P j) (h.Q j) (compose 21 resCharge)/(L:ℝ)^(-r)) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hq : 0 < h.Q j := SparsePairs.den_pos hw _
  have hd := decay_pos hp
  have hs := unitScale_pos hp hq
  have ha := resCharge_pos
  have hd' : decay (h.P j) ≤ 3 :=
    (Real.rpow_le_one_of_one_le_of_nonpos (Nat.one_le_cast.mpr hp)
      (by norm_num : (-0.005:ℝ) ≤ 0)).trans (by norm_num)
  intro s
  refine (priced_total hp _ s).trans ?_
  have hv := mul_le_mul_of_nonneg_left hF
    (div_nonneg (resPrice_nn hp hq (by norm_num : (0:ℝ) ≤ 21)) (by positivity : 0 ≤ (L:ℝ)^(-r)))
  refine le_trans ?_ (hv.trans ?_)
  · rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    rw [flat_norm]
    exact price_row (F:=F) (res_nonzero _ _ hn) hp hl (a.res_inverse hn)
  · have ht := mul_le_mul_of_nonneg_left
      (compose_le (by norm_num : (0:ℝ) ≤ 21) ha.le hd.le hd')
      (by positivity : 0 ≤ unitScale (h.P j) (h.Q j)/(4*Real.pi^2)/(L:ℝ)^(-r))
    unfold resPrice
    simp only [div_eq_mul_inv] at ht ⊢
    linarith only [ht]

def resLoss := compose 21 resCharge + 4*Real.pi^2*pathLoss

theorem resLoss_pos : 0 < resLoss := by
  have := compose_nn (by norm_num : (0:ℝ) ≤ 21) resCharge_pos.le
  have := pathLoss_pos
  unfold resLoss
  positivity

theorem Stages.priced_column (a : Stages h j) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (he : proj L f = f) (hft : ‖f‖ ≤ t)
    (hl : start (h.P j) < L) (hl' : L ≤ stop (h.P j))
    (ht : t ≤ 8*(h.P j:ℝ)^(-0.1499:ℝ)) (z : ℂ) (hz : ‖z‖ = 1) :
    Bound (priced (h.P j)) (Jet.unpack 0 (column ω r 0 f (cosine L z hz)))
      (resPrice (h.P j) (h.Q j) resLoss) := by
  have hp : 0 < h.P j := SparsePairs.den_pos hw _
  have hl₀ := Nat.zero_lt_of_lt hl
  obtain ⟨M,hm,hp',hm'⟩ := early_prefix h j hl₀ (hl'.trans a.stop_le)
  have hh := a.res_flat hl₀ (a.res_mass reg hf he hft hl₀ hl' ht)
  apply (path_approx h reg hf he hft hl ht hm hp' hm' (priced_nn _) (priced_neg _)
    (priced_le hp) hh z hz).mono
  apply le_of_eq
  unfold resPrice resLoss
  field_simp
  ring

end KAM.III.Sharp
