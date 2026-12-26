import KAM.I.JetLower
import KAM.I.GridCut
import KAM.I.GridBest

/-! Converting the two tail tests into suprema on the real unit ball. -/
noncomputable section
namespace KAM.I.Jet
open Strip Grid
open Wiener (X proj)

def polyNorm (F : X → X) := ballError F 0 1

def inputTail (F : X → X) (N : ℕ) := ballError F (fun x => F (proj N x)) 1

def outputTail (F : X → X) (N : ℕ) := ballError F (fun x => proj N (F x)) 1

def TailBound (ω r s : ℝ) (n : ℕ) (Q : X → X) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, ∀ f : X, ‖f‖ ≤ 1 →
    ‖Q f-Q (proj N f)‖ ≤ C * beyond n (K ω (r-s)) N ∧
    ‖Q f-proj N (Q f)‖ ≤ C * beyond n (K ω (r-s)) N

def TailComparison (ω r s : ℝ) (n : ℕ) (Q : X → X) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ,
    let H := beyond n (K ω (r-s)) N
    c * H ≤ inputTail Q N ∧ inputTail Q N ≤ C * H ∧
    c * H ≤ outputTail Q N ∧ outputTail Q N ≤ C * H

variable {ω r s c C : ℝ} {n N : ℕ} {F P Q : X → X}

theorem beyond_eq_phi (ω A : ℝ) (n N : ℕ) :
    beyond n (K ω A) N = phi ω (A-n) ((N:ℝ)+1) := by
  unfold beyond phi
  rw [H_eq_K]
  congr 1
  funext q
  have he : (N:ℝ) + 1 ≤ q ↔ N < q := by
    rw [← Nat.cast_succ,Nat.cast_le]
    exact Nat.succ_le_iff
  simp only [he]

theorem ball_witness (h : ∀ x : X, ‖x‖ ≤ 1 → ‖F x - P x‖ ≤ C)
    {x : X} (hx : ‖x‖ ≤ 1) : ‖F x-P x‖ ≤ ballError F P 1 := by
  have hb : BddAbove (errors F P 1) := by
    refine ⟨C,?_⟩
    rintro _ ⟨y,hy,rfl⟩
    exact h y hy
  exact le_csSup hb ⟨x,hx,rfl⟩

theorem polyNorm_le (h : ∀ x : X, ‖x‖ ≤ 1 → ‖F x‖ ≤ C) : polyNorm F ≤ C :=
  ballError_le zero_le_one (by simpa using h)

theorem le_polyNorm (h : ∀ x : X, ‖x‖ ≤ 1 → ‖F x‖ ≤ C)
    {x : X} (hx : ‖x‖ ≤ 1) : ‖F x‖ ≤ polyNorm F := by
  simpa [polyNorm] using ball_witness (F := F) (P := 0) (C := C) (by simpa using h) hx

theorem tail_lower (hc : 0 < c) (hb : ∀ x, ‖x‖ ≤ 1 → ‖F x-P x‖ ≤ C)
    (ht : ∀ q, N < q → ∃ x, ‖x‖ ≤ 1 ∧ c * Envelope.H n (K ω r) q ≤ ‖F x-P x‖) :
    c * beyond n (K ω r) N ≤ ballError F P 1 := by
  unfold beyond
  apply Envelope.scaled_sup_le hc
  intro q
  split
  · obtain ⟨x,hx,he⟩ := ht q (by assumption)
    exact he.trans (ball_witness hb hx)
  · rw [mul_zero]
    exact (norm_nonneg _).trans (ball_witness hb (x := 0) (by simp))

theorem Extends.tail_comparison (hQ : Extends ω r s (n+1) Q)
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s) (ht : TailBound ω r s n Q) :
    TailComparison ω r s n Q := by
  obtain ⟨c,hc,h⟩ := hQ.lower_tail hw hr hs
  obtain ⟨C,hC,hb⟩ := ht
  refine ⟨c,C,hc,hC,fun N => ?_⟩
  intro H
  have hi (x) (hx : ‖x‖ ≤ 1) := (hb N x hx).1
  have ho (x) (hx : ‖x‖ ≤ 1) := (hb N x hx).2
  refine ⟨tail_lower hc hi ?_,ballError_le zero_le_one hi,
    tail_lower hc ho ?_,ballError_le zero_le_one ho⟩
  · intro q hq
    obtain ⟨x,hx,_,hy,_⟩ := h N q hq
    exact ⟨x,hx,hy⟩
  · intro q hq
    obtain ⟨x,hx,_,_,hy⟩ := h N q hq
    exact ⟨x,hx,hy⟩

end KAM.I.Jet
