import KAM.III.LatticeWeights
import KAM.I.JetReal

/-! A real two-angle Fourier series with an injective frequency assignment and exact diagonal restriction. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

open scoped ComplexConjugate
open Filter

def angle (U : ℕ) (k : ℤ) (x z : ℝ) := wave (slow U k) x * wave (fast U k) z
def surface (U : ℕ) (f : Strip.Seq) (x z : ℝ) := ∑' k, f k * angle U k x z
def torus (U : ℕ) (f : Strip.Seq) (x z : ℝ) := (surface U f x z).re

theorem unique_pair (U : ℕ) : Function.Injective (fun k => (slow U k, fast U k)) := by
  intro i j h
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact (reconstruct U i).symm.trans (by rw [h₁,h₂,reconstruct])

theorem angle_norm (U : ℕ) (k : ℤ) (x z : ℝ) : ‖angle U k x z‖ = 1 := by
  rw [angle,norm_mul,wave_real,wave_real,one_mul]

theorem conj_wave (k : ℤ) (x : ℝ) : conj (wave (-k) x) = wave k x := by
  simp only [wave, ← Complex.exp_conj, map_mul, mode, Complex.conj_ofReal,
    Complex.conj_I,Int.cast_neg,mul_neg,Complex.ofReal_neg,map_neg,neg_mul,neg_neg]

theorem surface_real (U : ℕ) (h : RealSeq f) (x z : ℝ) :
    (torus U f x z:ℂ) = surface U f x z := by
  have he : conj (surface U f x z) = surface U f x z := by
    rw [surface,Complex.conj_tsum,← (Equiv.neg ℤ).tsum_eq
      (fun k => conj (f k * angle U k x z))]
    apply tsum_congr
    intro k
    change conj (f (-k) * angle U (-k) x z) = _
    rw [h,map_mul,starRingEnd_self_apply,angle,slow_neg,fast_neg,map_mul,
      conj_wave,conj_wave]
    rfl
  unfold torus
  obtain ⟨r,hr⟩ := Complex.conj_eq_iff_real.mp he
  rw [hr,Complex.ofReal_re]

theorem periodic_x (U : ℕ) (f : Strip.Seq) (z : ℝ) :
    Function.Periodic (fun x => torus U f x z) 1 := by
  intro x
  simp only [torus,surface,angle,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]

theorem periodic_z (U : ℕ) (f : Strip.Seq) (x : ℝ) :
    Function.Periodic (torus U f x) 1 := by
  intro z
  simp only [torus,surface,angle,Complex.ofReal_add,Complex.ofReal_one,wave_translate,wave_one,mul_one]

theorem wave_dilate (U : ℕ) (k : ℤ) (x : ℝ) : wave k ((U:ℝ)*x) = wave ((U:ℤ)*k) x := by
  unfold wave mode
  push_cast
  congr 1
  ring

theorem angle_diag (U : ℕ) (k : ℤ) (x : ℝ) : angle U k x (U*x) = wave k x := by
  rw [angle,Complex.ofReal_mul,wave_dilate,← wave_add,reconstruct]

theorem torus_diag (U : ℕ) (f : Strip.Seq) (x : ℝ) : torus U f x (U*x) = value f x := by
  simp only [torus,surface,angle_diag,value,eval]

end KAM.III.Lattice
