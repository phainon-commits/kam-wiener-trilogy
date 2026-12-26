import KAM.II.EffectivePolynomial
import KAM.II.EffectiveTrack

/-! Cost of rotations and both diagonal solves. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip Newton
variable {W K d b : ℕ} {A : Set ℝ} {M : Store} {f : Rows}

def Rotation (W : ℕ) (A : Set ℝ) (M : Store) (θ : Data → ℝ) :=
  ∀ b : ℕ, ∀ i : ℤ, i.natAbs ≤ W^b → Fast W A M (b+2) (fun p => wave i (θ p))

theorem rotation (hw : 2 ≤ W) (hm : Knows M) : Rotation W A M Data.ω :=
  fun _ _ hi => wave_cost hw hm hi

theorem reverse (hw : 2 ≤ W) (hm : Knows M) : Rotation W A M (fun p => -p.ω) := by
  intro b i hi
  simp only [wave_minus]
  exact wave_cost hw hm (by simpa using hi)

theorem Batch.shift (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^b)
    {θ : Data → ℝ} (hr : Rotation W A M θ) :
    Batch W A M K (max (b+2) d + 2) (fun p => translate (θ p) (f p)) :=
  h.diag hw (fun p i => wave i (θ p)) fun i hi => hr b i (hi.trans hk)

theorem Batch.solve (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^b)
    {θ : Data → ℝ} (hr : Rotation W A M θ) :
    Batch W A M K (max (b+6) d + 2) (fun p => solvePlus (θ p) (f p)) := by
  apply h.diag hw (fun p i => if i = 0 then 0 else (symbol (θ p) i)⁻¹)
  intro i hi
  by_cases he : i = 0
  · simp only [if_pos he]
    exact cheap _ _ .zero
  · simp only [if_neg he,symbol]
    simpa using ((hr b i (hi.trans hk)).op (cheap W 0 .one) hw .sub).inv hw

theorem Batch.minus (hw : 2 ≤ W) (h : Batch W A M K d f) (hk : K ≤ W^b)
    (hm : Knows M) :
    Batch W A M K (max (b+6) d + 4) (fun p => solveMinus p.ω (f p)) := by
  have hp := Batch.solve hw h hk (reverse hw hm)
  constructor
  · intro p i hi
    simp [solveMinus,hp.support p i hi]
  · intro i
    exact (hp.entry i).neg hw

theorem Batch.slope (hw : 2 ≤ W) (h : Batch W A M (W^2) 0 f) :
    Batch W A M (W^2) 16 (fun p => Newton.slope (f p)) :=
  (Batch.unit W (W^2) A M).add
    (h.diag (e:=12) hw (fun _ i => mode i) (fun _ hi => mode_cost (b:=2) hw hi)) hw

theorem Batch.jacobi (hw : 2 ≤ W) (h : Batch W A M (W^2) 0 f) (hm : Knows M) :
    Batch W A M (W^3) 26 (fun p => Newton.jacobi p.ω (f p)) := by
  have a := Batch.slope hw h
  have r := Batch.shift hw a (le_refl (W^2)) (rotation hw hm)
  exact ((a.conv r hw (le_refl (W^2))).enlarge
    (enlarge_sum hw (le_refl (W^2)) le_rfl)).raise hw (by decide)

theorem Batch.second (hw : 2 ≤ W) (h : Batch W A M (W^2) 0 f) (hm : Knows M) :
    Batch W A M (W^2) 10 (fun p => secondDiff p.ω (f p)) := by
  have a := Batch.shift hw h (le_refl (W^2)) (rotation hw hm)
  have r := Batch.shift hw h (le_refl (W^2)) (reverse hw hm)
  exact (a.sub h hw).add (r.sub h hw) hw

theorem Batch.project (h : Batch W A M K d f) (L : ℕ) :
    Batch W A M L d (fun p => Effective.project L (f p)) := by
  refine ⟨fun _ => project_support _ _,?_⟩
  intro i
  by_cases hi : i ≠ 0 ∧ i.natAbs ≤ L
  · simp only [Effective.project,if_pos hi]
    exact h.entry i
  · simp only [Effective.project,if_neg hi]
    exact cheap _ _ .zero

end KAM.II.Effective.Arithmetic
