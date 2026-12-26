import KAM.III.LatticeLength
import KAM.III.MomentSeries

/-! Regular residue weights retain the slow shift during nonlinear lattice composition. -/
noncomputable section
namespace KAM.III.Lattice
open KAM.I KAM.I.Strip KAM.I.Newton KAM.I.Flux

open KAM.II

variable {ω : ℝ} {N L U P : ℕ} {w : Window ω N} {i k : ℤ}

open KAM.III.Moment
variable {q p a b c ρ σ : ℝ} {d : ℕ} {f g : Strip.Seq}

def residue (U : ℕ) (q : ℝ) (k : ℤ) := 1 + len U k / q
def hybrid (d : ℕ) (U : ℕ) (q ρ : ℝ) (k : ℤ) := scaled d U ρ k * residue U q k
def enriched (d : ℕ) (U : ℕ) (q p ρ : ℝ) (k : ℤ) := hybrid d U q ρ k * residue U p k

theorem residue_one (hq : 0 < q) (U : ℕ) (k : ℤ) : 1 ≤ residue U q k :=
  le_add_of_nonneg_right (div_nonneg (len_nn U k) hq.le)

theorem residue_pos (hq : 0 < q) (U : ℕ) (k : ℤ) : 0 < residue U q k :=
  zero_lt_one.trans_le (residue_one hq U k)

theorem residue_reg (hu : 0 < U) (hq : 0 < q) : Regular (residue U q) := by
  refine ⟨residue_pos hq U, by simp [residue,len_zero hu (dvd_zero _)],?_⟩
  intro i j
  unfold residue
  have he := div_le_div_of_nonneg_right (len_add hu i j) hq.le
  rw [add_div] at he
  linarith only [he, mul_nonneg (div_nonneg (len_nn U i) hq.le) (div_nonneg (len_nn U j) hq.le)]

theorem regular_mul {W V : ℤ → ℝ} (hw : Regular W) (hv : Regular V) :
    Regular (fun i => W i * V i) := by
  refine ⟨fun k => mul_pos (hw.pos k) (hv.pos k),by rw [hw.zero,hv.zero,one_mul],?_⟩
  intro i j
  exact (mul_le_mul (hw.submul i j) (hv.submul i j) (hv.pos _).le
    (mul_pos (hw.pos _) (hw.pos _)).le).trans_eq (by ring)

theorem hybrid_good (hu : 0 < U) (hq : 0 < q) (hr : 0 ≤ ρ) :
    Regular (hybrid d U q ρ) :=
  regular_mul (scaled_good (by exact_mod_cast hu : (0:ℝ) < U) hr) (residue_reg hu hq)

theorem enriched_good (hu : 0 < U) (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ ρ) :
    Regular (enriched d U q p ρ) :=
  regular_mul (hybrid_good hu hq hr) (residue_reg hu hp)

theorem keep_enriched (hu : 0 < U) (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ ρ)
    (h : Control d U ρ f a) : Bound (enriched d U q p ρ) (keep U f) a := by
  refine Bound.by_majorant (enriched_good hu hq hp hr).pos h.mem ?_ h.le
  intro k
  by_cases hk : k ∈ multiples U
  · simp [keep, hk, enriched, hybrid, residue, len_zero hu (show (U:ℤ) ∣ k from hk)]
  · simp only [keep,Set.indicator_of_notMem hk,norm_zero,mul_zero]
    exact mul_nonneg (scaled_pos (by exact_mod_cast hu : (0:ℝ) < U) _).le (norm_nonneg _)

theorem forget_extra (hu : 0 < U) (hq : 0 < q) (hp : 0 < p) (hr : 0 ≤ ρ)
    (h : Bound (enriched d U q p ρ) f a) : Bound (hybrid d U q ρ) f a :=
  h.mono (hybrid_good hu hq hr).pos fun k =>
    le_mul_of_one_le_right ((hybrid_good hu hq hr).pos k).le (residue_one hp U k)

theorem forget_residue (hu : 0 < U) (hq : 0 < q)
    (h : Bound (hybrid d U q ρ) f a) : Control d U ρ f a :=
  h.mono (scaled_pos (by exact_mod_cast hu : (0:ℝ) < U)) fun k =>
    le_mul_of_one_le_right (scaled_pos (by exact_mod_cast hu : (0:ℝ) < U) k).le
      (residue_one hq U k)

end KAM.III.Lattice
