import KAM.III.PairLoudGenuine
import KAM.II.TransferLower
import KAM.II.ColumnCarrier
import KAM.II.PhaseEnergy

/-! A quantitative clipping estimate for the actual carrier of a smooth lift. -/
noncomputable section
namespace KAM.III.History.Loud
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II Recovery Filter
open Wiener (X proj)

variable {ω C t : ℝ} {f : X} {N P L : ℕ}

theorem carrier_row_distance {u v : Seq} (hu : Mem 0 u) (hv : Mem 0 v)
    (hur : RealSeq u) (hvr : RealSeq v) (L : ℕ) (i : ℤ) :
    |‖carrier (L:ℤ) u i‖-‖carrier (L:ℤ) v i‖| ≤ 2*Real.pi*L*size 0 (u-v) := by
  let X := carrier (L:ℤ) u
  let Y := carrier (L:ℤ) v
  have hX := mem_carrier hu le_rfl (L:ℤ)
  have hY := mem_carrier hv le_rfl (L:ℤ)
  have hxy := (hX.sub hY).1.fourier le_rfl i
  apply (abs_norm_sub_norm_le _ _).trans
  change ‖(X-Y) i‖ ≤ _
  rw [← hxy]
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 2*Real.pi*L*size 0 (u-v)) ?_).trans_eq (by norm_num)
  intro x hx
  rw [norm_mul,Profile.wave_conjugate,wave_real,mul_one,hX.eval_sub hY (by simp)]
  exact carrier_distance hu hv hur hvr le_rfl L x

theorem actual_error (a : Assumptions ω 2 1 r 0) (reg : Shell.Regime ω 2 1 C r)
    (ht : 0 < t) (htS : t ≤ Shell.small 2 C r) (hf : ‖f‖ ≤ t) :
    ‖Shell.actual ω r 0 f-Shell.actual ω r 0 (proj N f)‖ ≤
      actualB ω r 0 N (fun _ => True) t := by
  obtain ⟨M,hM⟩ := actual_bounded a reg ht htS
  apply le_risk (errors_bdd (r:=2*M) ?_) ⟨hf,trivial⟩
  intro g hg
  exact (norm_sub_le _ _).trans ((add_le_add (hM _ hg.1)
    (hM _ ((Wiener.proj_norm _ _).trans hg.1))).trans_eq (by ring))

theorem clipped_mass {S : Finset ℤ} (a : Assumptions ω 2 1 r 0)
    (reg : Shell.Regime ω 2 1 C r) (ht : 0 < t) (htS : t ≤ Shell.small 2 C r)
    (hf : ‖f‖ ≤ t) (hS : ∀ i ∈ S, |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (P:ℤ) ∣ i) :
    (∑ i ∈ S, ‖carrier (L:ℤ) (axis ω r 0 f) i‖) ≤
      projectedMass P L (carrier (L:ℤ) (axis ω r 0 (proj N f))) +
      S.card*(2*Real.pi*L*actualB ω r 0 N (fun _ => True) t) := by
  let u := axis ω r 0 f
  let v := axis ω r 0 (proj N f)
  let E := actualB ω r 0 N (fun _ => True) t
  have hu := (full_axis a reg (hf.trans htS)).mem
  have hv : Mem 0 v := (full_axis a reg ((Wiener.proj_norm N f).trans (hf.trans htS))).mem
  have hF : size 0 (u-v) = ‖Shell.actual ω r 0 f-Shell.actual ω r 0 (proj N f)‖ := by
    rw [Jet.unpack_norm 0,map_sub]
    simp [u,v,axis,Strip.size,mass,Strip.weight,Wiener.size,Wiener.weight]
  have hrow (i : ℤ) : ‖carrier (L:ℤ) u i‖ ≤ ‖carrier (L:ℤ) v i‖+2*Real.pi*L*E := by
    have h := carrier_row_distance hu hv (Jet.unpack_real _ _).2 (Jet.unpack_real _ _).2 L i
    have hE := (mul_le_mul_of_nonneg_left (hF.le.trans (actual_error (N:=N) a reg ht htS hf))
      (by positivity : 0 ≤ 2*Real.pi*L))
    linarith only [(le_abs_self _).trans h,hE]
  have hc := (mem_carrier hv le_rfl (L:ℤ)).abs_summable le_rfl
  let g := fun i : ℤ => if |(i:ℝ)-L| ≤ (L:ℝ)/10 ∧ (P:ℤ) ∣ i then
    ‖carrier (L:ℤ) v i‖ else 0
  have hg₀ : ∀ i, 0 ≤ g i := by intro i; unfold g; split <;> positivity
  have hg : Summable g := hc.of_nonneg_of_le hg₀ (fun i => by unfold g; split <;> first | exact le_rfl | exact norm_nonneg _)
  have hm : (∑ i ∈ S, ‖carrier (L:ℤ) v i‖) ≤ projectedMass P L (carrier (L:ℤ) v) := by
    unfold projectedMass
    change _ ≤ ∑' i, g i
    calc
      _ = ∑ i ∈ S, g i := by apply Finset.sum_congr rfl; intro i hi; exact (if_pos (hS i hi)).symm
      _ ≤ _ := hg.sum_le_tsum _ (fun i _ => hg₀ i)
  calc
    _ ≤ ∑ i ∈ S, (‖carrier (L:ℤ) v i‖+2*Real.pi*L*E) := Finset.sum_le_sum fun i _ => hrow i
    _ = _ + S.card*(2*Real.pi*L*E) := by rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add hm le_rfl

theorem central_card {S : Finset ℤ} (hS : ∀ i ∈ S, |(i:ℝ)-L| ≤ (L:ℝ)/10) :
    S.card ≤ 2*L+1 := by
  have hs : S ⊆ Finset.Icc (0:ℤ) (2*(L:ℤ)) := by
    intro i hi
    obtain ⟨h₀,h₁⟩ := abs_le.mp (hS i hi)
    exact Finset.mem_Icc.mpr ⟨by exact_mod_cast (show (0:ℝ) ≤ (i:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) L]),
      by exact_mod_cast (show (i:ℝ) ≤ 2*(L:ℝ) by linarith [Nat.cast_nonneg (α:=ℝ) L])⟩
  exact (Finset.card_le_card hs).trans (by rw [Int.card_Icc]; omega)

end KAM.III.History.Loud
