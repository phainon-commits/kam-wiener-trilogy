import KAM.I.StripParseval
import KAM.I.NewtonData
import KAM.I.StripDifference

/-! Geometry of unit-modulus phases on the real axis. -/
noncomputable section
namespace KAM.II
open KAM.I KAM.I.Strip

structure Phase (f : Strip.Seq) : Prop where
  mem : Mem 0 f
  unit : ∀ x : ℝ, ‖eval f x‖ = 1

def NearPhase (f g : Strip.Seq) (D : ℝ) : Prop :=
  ∀ x : ℝ, ‖eval f x - eval g x‖ ≤ D

variable {f g : Strip.Seq} {D : ℝ}

theorem axis_energy (hf : Mem 0 f) (hb : ∀ x : ℝ, ‖eval f x‖ ≤ D) (S : Finset ℕ) :
    (∑ i ∈ S, ‖f i‖^2) ≤ D^2 := by
  have hu := line_energy (y := 0) (M := D) (f := f) (by simpa using hf)
    (fun x => by simpa using hb x) (S.image (fun i : ℕ => (i:ℤ)))
  rw [Finset.sum_image (by intro i _ j _ h; exact Int.ofNat_inj.mp h)] at hu
  simpa [line,wave,mode] using hu

theorem axis_point (hf : Mem 0 f) (hD : 0 ≤ D) (hb : ∀ x : ℝ, ‖eval f x‖ ≤ D) (i : ℕ) :
    ‖f i‖ ≤ D :=
  le_of_sq_le_sq (by simpa using axis_energy hf hb {i}) hD

theorem Phase.energy (hf : Phase f) (S : Finset ℕ) : (∑ i ∈ S, ‖f i‖^2) ≤ 1 := by
  simpa using axis_energy hf.mem (fun x => (hf.unit x).le) S

theorem Phase.coeff (hf : Phase f) (i : ℕ) : ‖f i‖ ≤ 1 :=
  axis_point hf.mem zero_le_one (fun x => (hf.unit x).le) i

theorem Phase.rest (hf : Phase f) (S : Finset ℕ) {a i : ℕ} (ha : a ∈ S)
    (hi : i ∈ S.erase a) : ‖f i‖ ≤ Real.sqrt (1-‖f a‖^2) := by
  have he := hf.energy S
  rw [← Finset.add_sum_erase _ _ ha] at he
  have hu := Finset.single_le_sum (f := fun j : ℕ => ‖f j‖^2) (fun _ _ => sq_nonneg _) hi
  exact Real.le_sqrt_of_sq_le (by linarith)

theorem NearPhase.distance (h : NearPhase f g D) (hf : Phase f) (hg : Phase g) (i : ℕ) :
    |‖f i‖-‖g i‖| ≤ D := by
  have hD : 0 ≤ D := (norm_nonneg _).trans (h 0)
  refine (abs_norm_sub_norm_le _ _).trans ?_
  apply axis_point (hf.mem.sub hg.mem).1 hD _ i
  intro x
  rw [hf.mem.eval_sub hg.mem (by simp)]
  exact h x

end KAM.II
