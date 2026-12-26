import KAM.III.RationalRegularGroupExact
import KAM.III.RationalRoutedAverage

noncomputable section
namespace KAM.III
open Classical Finset Set Polynomial KAM.I.Strip

theorem rational_regular_group_average {P U D : ℕ} {r : ℤ}
    (hP : 1 < (P:ℝ)) (hU : 0 < (U:ℝ)) (hD : 0 < D)
    (I : Cells.Arc U) {a : ℝ → ℝ} (ha : ∀ x, |a x| ≤ 1)
    {u v Jd : Seq} {L R w T ell M n₀ C₀ C₁ : ℝ} (i : Fin 8) (z : ℝ) (g : ℤ×ℤ)
    {p : ℝ[X]} {B : ℚ → ℝ} {t : ℝ} {Q : Finset ℚ}
    (part : RationalBandPartition p B t Q (rationalPlanCuts P U p) (fun n : ℤ => (n:ℝ)/U) 0 r)
    (hr : r=(U:ℤ)-1)
    (law : RationalIntervalLaw u v Jd P U L M rationalCutoff)
    (hC₀ : 0 ≤ C₀) (hC₁ : 1 ≤ C₁) (hConst : rationalIntervalConstant M ≤ C₁)
    (hCN : C₀*(C₀+3) ≤ C₁-1)
    (hQbound : (Q.card:ℝ) ≤ C₀*(P:ℝ)^n₀) (hp : (p.natDegree:ℝ) ≤ (P:ℝ)^(0.120:ℝ))
    (hBoundary : ((rationalPlanCuts P U p).card:ℝ) ≤ C₀*(P:ℝ)^(0.120:ℝ))
    (hQ : ∀ ν∈Finset.Ico 1 D, ∀ j∈rationalGroupShifts P U ν R w T ell i g, rationalLabel ν j∈Q)
    (hBand : ∀ ν∈Finset.Ico 1 D, ∀ j∈rationalGroupShifts P U ν R w T ell i g,
      ∀ b∈Cells.blocks P U, ∀ n ∈ Cells.pairs (Cells.mask P U b (slowClass P p U) i) ν,
      let s := Cells.shift P U ν j
      rationalSlopeMask u v U ν n s (rationalFinalEta P U T ell w i ν j) rationalCutoff z*
        rationalNearKernel I a (Flow.liftJet u 0) v 0 Jd L ν n s z ≠ 0 →
          |p.eval ((n:ℝ)/U)-B (rationalLabel ν j)| ≤ t) :
    let S := rationalGroupLags P U D R w T ell i g (part.parts.image Prod.fst)
    let shift (q : ℕ×ℚ) := Cells.shift P U q.1 (rationalLabelIndex q.1 q.2)
    let left (_q : ℕ×ℚ) k := (part.lo k:ℝ)/U
    let right (q : ℕ×ℚ) k := ((max (part.lo k) (rationalPieceLast part q.1 k):ℤ):ℝ)/U
    ∀ geometry : ∀ q∈S, ∀ k∈part.parts, k.1=q.2 →
      RationalSignedIntervalData u v P U q.1 z (shift q) L M w (rationalBinExp P g.1) n₀ (left q k) (right q k),
    (∀ q (hq : q∈S) k (hk : k∈part.parts) (e : k.1=q.2),
      (geometry q hq k hk e).ledger=rationalPlanLedger P w ell g q.1) →
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U,
      ‖rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t‖)/(D:ℝ) ≤
      C₁^3*(P:ℝ)^(-w-0.0002) := by
  let S := rationalGroupLags P U D R w T ell i g (part.parts.image Prod.fst)
  let shift (q : ℕ×ℚ) := Cells.shift P U q.1 (rationalLabelIndex q.1 q.2)
  let left (_q : ℕ×ℚ) k := (part.lo k:ℝ)/U
  let right (q : ℕ×ℚ) k := ((max (part.lo k) (rationalPieceLast part q.1 k):ℤ):ℝ)/U
  dsimp only
  intro geometry hLedger
  let F (ν : ℕ) (k : ℚ×ℕ) :=
    if hq : (ν,k.1)∈S then if hk : k∈part.parts then
      let d := geometry (ν,k.1) hq k hk rfl
      rationalIntervalValue u v Jd rationalCutoff P U ν z (shift (ν,k.1)) L
        (left (ν,k.1) k) (right (ν,k.1) k) d.ledger.betaExp
    else 0 else 0
  let A (q : ℕ×ℚ) : ℂ := if z/(U:ℝ)∈I.overlap (shift q) then
    (a (z+(U:ℝ)*shift q):ℂ)*a z else 0
  let keep (ν : ℕ) (k : ℚ×ℕ) := slowClass P p U (part.lo k)=i ∧ part.lo k≤rationalPieceLast part ν k
  have hA (q : ℕ×ℚ) (_hq : q∈S) : ‖A q‖ ≤ 1 := by
    unfold A
    split
    · simp only [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_one₀ (ha _) (abs_nonneg _) (ha _)
    · simp
  have hGrid : StrictMono (fun n : ℤ => (n:ℝ)/U) :=
    fun _ _ h => div_lt_div_of_pos_right (Int.cast_lt.mpr h) hU
  have hLast : (r:ℝ)/U ≤ 1 := by
    apply (div_le_iff₀ hU).2
    rw [hr,Int.cast_sub,Int.cast_natCast,Int.cast_one,one_mul]
    linarith
  have hMv (q : ℕ×ℚ) (hq : q∈S) := rational_groupLags_mem.mp hq
  have hDen q (hq : q∈S) : (P:ℝ)^(rationalBinExp P g.1)/C₁ ≤ (q.2.den:ℝ) := by
    have H := hMv q hq
    have hj := H.2.2.2
    have hν := (Finset.mem_Ico.mp H.1).1
    have hq' := rationalLabel_rationalLabelIndex hν q.2 H.2.2.1
    have hh := (mem_filter.mp (mem_filter.mp hj).1).2
    have hSize := hh.2.2.1
    have hKey := (mem_filter.mp hj).2
    rw [hq'] at hSize hKey
    have hL := (rational_plan_label_dyadic hP q.2 hSize).1
    rw [hKey] at hL
    exact (div_le_self (by positivity) hC₁).trans hL
  have hClip (q : ℕ×ℚ) (_hq : q∈S) (k : ℚ×ℕ) (hk : k∈part.parts) (_ : k.1=q.2) :
      (part.lo k:ℝ)/U ≤ left q k ∧ right q k ≤ (part.hi k:ℝ)/U := by
    refine ⟨le_rfl,div_le_div_of_nonneg_right (Int.cast_le.mpr ?_) hU.le⟩
    exact max_le (part.ends k hk).2.1 (rational_pieceLast_bound part q.1 k)
  have hGroup := rational_group_from_interval_law law hP.le part hGrid (by simp) hLast hD shift left right
    hC₀ hC₁ hConst hCN hQbound hp hBoundary
    (fun q hq => ⟨(Finset.mem_Ico.mp (hMv q hq).1).1,(Finset.mem_Ico.mp (hMv q hq).1).2.le,(hMv q hq).2.2.1⟩)
    hDen (fun q hq => (hMv q hq).2.1) hClip geometry
  refine rational_routed_paired_average (Finset.Ico 1 D) (Cells.blocks P U) S part.parts
    (fun k => rationalBlockOwner P (part.lo k)) Prod.fst F A keep hA hGroup
    (fun ν b => rationalRegularGroup (P:=P) (ν:=ν) I a u v Jd L R w T ell i b z g p B t)
    (fun ν hν b hb => ?_)
  rw [rational_regular_group_exact hP.le hU hν I a u v Jd L R w T ell i z g part hr (hQ ν hν)
    (fun j hj n hn => hBand ν hν j hj b hb n hn)]
  apply sum_congr rfl
  rintro ⟨l,q⟩ hq
  obtain ⟨hS,hl⟩ := mem_filter.mp hq
  change l=ν at hl
  subst l
  dsimp only
  refine sum_congr (by ext k; simp only [mem_filter,keep]) ?_
  intro k hk
  simp only [mem_filter,keep] at hk
  obtain ⟨hk₀,_hOwner,hLabel,_hClass,hActive⟩ := hk
  have hQk : (ν,k.1)∈S := by rw [hLabel]; exact hS
  simp only [F,dif_pos hQk,dif_pos hk₀,hLedger,right,max_eq_right hActive,left,A,shift,hLabel]

end KAM.III
