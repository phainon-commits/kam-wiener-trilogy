import KAM.III.LatticeTangent

/-! Lattice derivative gain for jets, using only real suprema at the input. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

open scoped ComplexConjugate
open Filter

theorem jet_keep (U d : ℕ) (f : Strip.Seq) :
    fourierJet d (keep U f) = keep U (fourierJet d f) := by
  funext k
  by_cases hk : k ∈ multiples U <;> simp [fourierJet,Coeff.diagonal_apply,keep,hk]

theorem jet_drop (U d : ℕ) (f : Strip.Seq) :
    fourierJet d (Lattice.drop U f) = Lattice.drop U (fourierJet d f) := by
  funext k
  by_cases hk : k ∈ off U <;> simp [fourierJet,Coeff.diagonal_apply,Lattice.drop,hk]

theorem jet_real (hf : RealSeq f) (n : ℕ) : RealSeq (fourierJet n f) := by
  induction n with
  | zero => rwa [fourierJet_zero]
  | succ n ih => rw [fourierJet_succ]; exact ih.differentiated

theorem keep_jet_bound (hu : 0 < U) (hr : 0 < ρ) (hf : Mem ρ f) (hh : RealSeq f)
    (ha : ∀ t : ℝ, |evalJet f d t| ≤ a) (x : ℝ) :
    |evalJet (keep U f) d x| ≤ a := by
  unfold evalJet
  rw [jet_keep]
  apply (Complex.abs_re_le_norm _).trans
  refine History.lattice_average_sup hu (fourierJet_mem hr hf d) ?_ x (half_pos hr).le
  intro y
  rw [← (jet_real hh d).eval_real y, Complex.norm_real, Real.norm_eq_abs]
  exact ha y

theorem jet_period (hu : 0 < U) (hr : 0 < ρ) (hf : Mem ρ f) (d : ℕ) :
    Function.Periodic (evalJet (keep U f) d) (1/U) := by
  unfold evalJet
  rw [jet_keep]
  exact fun x => congrArg Complex.re
    (History.lattice_eval_periodic hu (fourierJet_mem hr hf d) (half_pos hr).le x)

theorem full_gain (u : CF.Pair ω) (hr : 0 < ρ) (hf : Mem ρ f) (hh : RealSeq f)
    (ha : ∀ t : ℝ, |evalJet f d (t+ω)-evalJet f d t| ≤ a)
    (hb : ∀ t : ℝ, |evalJet (keep u.q f) (d+2) t| ≤ b) (x : ℝ) :
    |evalJet (keep u.q f) (d+1) x| ≤ 2*u.q*u.Q*a + b/(u.q*u.Q:ℝ) := by
  have hm : Mem ρ (keep u.q f) := (Flow.restrict_set hf (multiples u.q)).1
  refine shift_gain u (evalJet_hasDeriv hr hm d) (evalJet_hasDeriv hr hm (d+1)) hb ?_
    (jet_period u.hq hr hf d) x
  intro t
  rw [← evalJet_edge hm hr]
  have he : edgeDifference ω (keep u.q f) = keep u.q (edgeDifference ω f) := by
    funext k
    by_cases hk : k ∈ multiples u.q <;> simp [edgeDifference,keep,hk,translate]
  rw [he]
  have hE : Mem ρ (edgeDifference ω f) := (Flow.edge_mem ω hf).1
  exact keep_jet_bound u.hq hr hE ((hh.translated ω).minus hh)
    (fun y => by rw [evalJet_edge hf hr]; exact ha y) t

end KAM.III.Lattice
