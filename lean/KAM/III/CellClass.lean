import KAM.III.CellAverageEnergy

/-! A complete class bound from its normalized mean correlation. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}

variable {ι : Type*} {T : Finset ι} {J : ι → Chunk U}


def classMass (T : Finset ι) (J : ι → Chunk U) (A H : ℝ → ℝ) (P : ℕ) (R : Finset ℤ) :=
  ∑ m ∈ R, ‖∑ i ∈ T, (J i).valueAt A H P m‖

theorem class_estimate (s : Scale P U L l w) (hv : Valid T J P l w G D)
    (hd : 0 < D) (h : Signal P H G B) (ha : Weight A M)
    (hm : M ≤ (P:ℝ)^(0.52:ℝ)) (hR : (R.card:ℝ) ≤ (P:ℝ)^(0.516:ℝ))
    (hE : average T J A H P D ≤ (P:ℝ)^(-w-0.00007)) :
    classMass T J A H P R ≤ (P:ℝ)^(max 0 (l-alpha) - 0.000029) := by
  let N := max 0 (l-alpha)-0.00003
  have hp := s.toLarge
  have hu := kept_total s hv hd h ha R hE
  unfold classMass
  refine (sum_le_sum (fun m _ => norm_sum_le T (fun i => (J i).valueAt A H P m))).trans ?_
  rw [sum_comm]
  refine (sum_le_sum (fun i hi => (J i).excluded s (hv.2 i hi) h ha hm hR)).trans ?_
  rw [sum_add_distrib]
  have hk := hp.sum hv.1 (f:=fun _ => (P:ℝ)^(-0.16:ℝ))
    (b:=-0.16) (fun _ _ => le_rfl)
  have hz : (0.071933:ℝ)+ -0.16 ≤ N := by unfold N; linarith [le_max_left (0:ℝ) (l-alpha)]
  refine (add_le_add hu (hk.trans (hp.raise hz))).trans ?_
  rw [← two_mul]
  exact ((hp.two.mul (hp.power N)).relax (by unfold N fee; linarith)).le

theorem central_rows_card (s : Scale P U L l w)
    (hR : ∀ m ∈ R, |(P:ℝ)*m-L| ≤ (L:ℝ)/4) :
    (R.card:ℝ) ≤ (P:ℝ)^(0.516:ℝ) := by
  have hp := s.toLarge
  refine (guarded_grid_card hp (by norm_num : (0:ℝ) ≤ 0.5155) ?_).trans
    (hp.raise (by norm_num [fee]))
  intro i hi j hj
  have he := (abs_sub_le ((P:ℝ)*i) L ((P:ℝ)*j)).trans
    (add_le_add (hR i hi) ((abs_sub_comm _ _).le.trans (hR j hj)))
  rw [← mul_sub,abs_mul,abs_of_pos hp.pos] at he
  refine he.trans (le_trans ?_ (s.size.le.trans (hp.raise (by linarith [s.coarse.2]))))
  linarith [Nat.cast_nonneg (α:=ℝ) L]

end KAM.III.Cells
