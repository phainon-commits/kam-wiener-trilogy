import KAM.III.CellCarrier

/-! Translation to fast coordinates without changing the absolute phase. -/
noncomputable section
namespace KAM.III.Cells
open KAM.I KAM.I.Strip KAM.II KAM.II.Packet MeasureTheory Finset
open scoped ComplexConjugate

variable {P U L N D : ℕ} {x y a b c d : ℝ} {k i j n : ℤ} {F G : ℝ → ℂ}

open Flow
variable {p M w l q r z : ℝ} {S R : Finset ℤ} {A H G B : ℝ → ℝ}


def rowPhase (H : ℝ → ℝ) (i : ℤ) (X x : ℝ) := H (x+X)-(i:ℝ)*(x+X)

theorem wave_phase (θ x : ℝ) (i : ℤ) :
    waveR θ * wave (-i) x = waveR (θ-(i:ℝ)*x) := by
  rw [sub_eq_add_neg,waveR_add,← neg_mul,← Int.cast_neg, waveR_cast_mul]

theorem Arc.row_moment (I : Arc U) (hU : 0 < U) (hn : n ∈ cells U)
    (A H : ℝ → ℝ) (i : ℤ) :
    moment (I.trace A H n) i =
    ∫ x in I.left..I.right, (A x:ℂ)*waveR (rowPhase H i (node U n) x) := by
  let T := Set.Ioc (I.left+node U n) (I.right+node U n)
  let f := fun x => (A (x-node U n):ℂ)*waveR (H x-(i:ℝ)*x)
  have he : (fun x : ℝ => I.trace A H n x*wave (-i) x) = T.indicator f := by
    funext x
    by_cases hx : x ∈ T
    · rw [Set.indicator_of_mem hx, trace,clip,Set.indicator_of_mem hx,mul_assoc,wave_phase]
    rw [Set.indicator_of_notMem hx, trace,clip,Set.indicator_of_notMem hx,zero_mul]
  have he' : Set.Ioc (0:ℝ) 1 ∩ T = T := by
    have h := I.edges hU hn
    exact Set.inter_eq_self_of_subset_right (fun _ hx => ⟨h.1.trans_lt hx.1,hx.2.trans h.2⟩)
  rw [moment,he,intervalIntegral.integral_of_le zero_le_one,setIntegral_indicator
    (show MeasurableSet T from measurableSet_Ioc),he']
  unfold T
  rw [← intervalIntegral.integral_of_le (add_le_add_left I.order (node U n)),
    ← intervalIntegral.integral_comp_add_right]
  simp only [f,add_sub_cancel_right,rowPhase]

theorem Arc.omit_moment (I : Arc U) (s : Scale P U L l w) (h : Signal P H G B)
    (ha : Weight A M) (hm : M ≤ (P:ℝ)^(0.52:ℝ))
    (hs : S ⊆ cells U) (hn : n ∈ S) (hi : ¬ I.possible P G S i) :
    ‖moment (I.trace A H n) ((P:ℤ)*i)‖ ≤ (P:ℝ)^(-1.11:ℝ) := by
  have g := s.toLarge
  let X := node U n
  let t := (P:ℤ)*i
  let J := fun x => G (x+X) - (t:ℝ)
  have hJ (x : ℝ) : HasDerivAt (rowPhase H t X) (J x) x := by
    have h₀ := ((hasDerivAt_id' x).add_const X).const_mul (t:ℝ)
    rw [mul_one] at h₀
    exact ((h.first _).comp_add_const x X).sub h₀
  have hK (x : ℝ) : HasDerivAt J (B (x+X)) x :=
    ((h.second _).comp_add_const x X).sub_const _
  rw [I.row_moment s.mesh (hs hn)]
  refine (g.arc_cost (q:=0.728) (z:=1.35) (r:=(P:ℝ)^(1.35:ℝ))
    ha I.order hm (by norm_num) le_rfl (I.length s) hJ hK
    (h.regular.comp (continuous_id.add continuous_const)) ?_ ?_).trans (g.raise (by norm_num))
  · intro x hx
    unfold J X t
    push_cast
    exact le_of_not_ge fun hv => hi ⟨n,hn,x,hx,hv⟩
  intro x _
  rw [← Real.rpow_add g.pos]
  exact (h.bound _).trans (g.raise (by norm_num))

end KAM.III.Cells
