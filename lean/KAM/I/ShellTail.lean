import KAM.I.FitAssembly
import KAM.I.FitActual

/-! Assembly of the actual dyadic Taylor rows. -/
noncomputable section
namespace KAM.I.Fit
open Grid Envelope
open Strip (K)
open Wiener (X proj)
open Jet (Forms Extends)

variable {ω r s l L : ℝ} {n : ℕ} {P Q : ℕ → X → X} {A : Forms}

def taylor (n : ℕ) (A : Forms) (x : X) : X :=
  ∑ j ∈ Finset.range (n+1), diag A x j

theorem taylor_degree (n : ℕ) (A : Forms) : DegreeLE n (taylor n A) :=
  ⟨A,fun _ => rfl⟩

theorem Section.unique (p : Section n ω r s P) (q : Section n ω r s Q) : P = Q := by
  funext i x
  obtain ⟨a,ha,hf⟩ := p.rows i x
  obtain ⟨b,hb,hg⟩ := q.rows i x
  specialize ha 1
  specialize hb 1
  simp only [one_smul] at ha hb
  rw [ha,hb]
  apply Finset.sum_congr rfl
  intro j hj
  have h := Finset.mem_range.mp hj
  rw [Jet.unpack_inj s ((hf j h).trans (hg j h).symm)]

theorem Section.taylor_pref (p : Section n ω r s P)
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n → Extends ω r s j (fun x => diag A x j))
    (i : ℕ) (x : X) : P i x = taylor n A (pref i x) := by
  rw [p.unique (global_section hz he)]
  rfl

theorem Section.tail_data (p : Section (n+1) ω r s P)
    (hz : ∀ x, diag A x 0 = 0)
    (he : ∀ j, 1 ≤ j → j ≤ n+1 → Extends ω r s j (fun x => diag A x j))
    (hu : ∀ N, ∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n →
      ‖diag A f (j+1) - diag A (proj (size N) f) (j+1)‖ ≤
        L * beyond j (K ω (r-s)) (size N))
    (hl : ∀ N q, size N < q → ∃ f, ‖f‖ ≤ 1 ∧
      l * H n (K ω (r-s)) q ≤ ‖diag A f (n+1) - diag A (proj (size N) f) (n+1)‖) :
    TailData n ω (r-s) l L (taylor (n+1) A) P := by
  refine ⟨taylor_degree _ _,?_⟩
  intro N
  refine ⟨fun f j => diag A f j - diag A (proj (size N) f) j,?_,
    fun f => by simp [hz],hu N,hl N⟩
  intro f z
  rw [p.taylor_pref hz he,map_smul]
  change taylor (n+1) A (z • f) - taylor (n+1) A (z • proj (size N) f) = _
  unfold taylor diag
  rw [ray_eval,ray_eval]
  simp only [row,diag,smul_sub,Finset.sum_sub_distrib]

end KAM.I.Fit
