import KAM.III.RationalPlanLarge
import KAM.III.RationalCandidate

noncomputable section
namespace KAM.III
open Classical Finset KAM.I.Strip

theorem rational_large_witness_average {U P D : ℕ} {w R C : ℝ}
    (cls : ℤ → Fin 8) (i : Fin 8) (center : ℤ → ℝ)
    (f : ℕ → ℤ → ℤ → ℂ)
    (hP : 1 ≤ (P:ℝ)) (hU : 0 < U) (hD : 0 < D)
    (hw : 0 ≤ w) (hw' : w ≤ 0.00958) (hC : 1 ≤ C)
    (hD' : (D:ℝ) ≤ C*(P:ℝ)^(0.156:ℝ))
    (hNear : ∀ ν∈Finset.Ico 1 D, ∀ j∈Cells.nearby P U ν R w, ∀ n∈Cells.cells U,
      f ν j n≠0 → |((rationalLabel ν j):ℝ)-center n| ≤ C*(P:ℝ)^(-(0.189:ℝ)))
    (hBound : ∀ ν j n, ‖f ν j n‖ ≤ 1/(U:ℝ))
    (hSingle : ∀ ν∈Finset.Ico 1 D, ∀ n j k, f ν j n≠0 → f ν k n≠0 → j=k) :
    (∑ ν ∈ Finset.Ico 1 D, ∑ b ∈ Cells.blocks P U, ‖∑ j ∈ Cells.nearby P U ν R w,
      ∑ n ∈ Cells.pairs (Cells.mask P U b cls i) ν,
      if (P:ℝ)^(w+0.00012) < ((rationalLabel ν j).den:ℝ) then f ν j n else 0‖)/(D:ℝ) ≤
      (4+16*C^2)*(P:ℝ)^(-w-0.00012) := by
  let S := Finset.Ico 1 D
  let J ν := Cells.nearby P U ν R w
  let A (ν : ℕ) (j n : ℤ) : Prop :=
    j∈J ν ∧ (P:ℝ)^(w+0.00012) < ((rationalLabel ν j).den:ℝ) ∧ f ν j n≠0
  let lags n := S.filter (fun ν => ∃ j, A ν j n)
  let label n ν := if h : ∃ j, A ν j n then rationalLabel ν (Classical.choose h) else 0
  let F (ν : ℕ) (_b : ℕ) (j n : ℤ) :=
    if ν∈S ∧ A ν j n then f ν j n else 0
  have hM (ν : ℕ) (n : ℤ) (h : ν∈lags n) :
      ∃ j, A ν j n ∧ label n ν=rationalLabel ν j := by
    have H := (mem_filter.mp h).2
    exact ⟨Classical.choose H,Classical.choose_spec H,dif_pos H⟩
  have hν (n : ℤ) (_hn : n∈Cells.cells U) (ν : ℕ) (h : ν∈lags n) :
      1 ≤ ν ∧ ν ≤ D ∧ (label n ν).den ∣ ν := by
    obtain ⟨j,_hj,he⟩ := hM ν n h
    have H := Finset.mem_Ico.mp (mem_filter.mp h).1
    exact ⟨H.1,H.2.le,by rw [he]; exact rationalLabel_den ν j⟩
  have hden (n : ℤ) (_hn : n∈Cells.cells U) (ν : ℕ) (h : ν∈lags n) :
      (P:ℝ)^(w+0.00012) ≤ ((label n ν).den:ℝ) := by
    obtain ⟨j,hj,he⟩ := hM ν n h
    rw [he]
    exact hj.2.1.le
  have hNear' (n : ℤ) (hn : n∈Cells.cells U) (ν : ℕ) (h : ν∈lags n) :
      |((label n ν):ℝ)-center n| ≤ C*(P:ℝ)^(-(0.189:ℝ)) := by
    obtain ⟨j,hj,he⟩ := hM ν n h
    rw [he]
    exact hNear ν (mem_filter.mp h).1 j hj.1 n hn hj.2.2
  have hF ν b j n : ‖F ν b j n‖ ≤ 1/(U:ℝ) := by
    unfold F
    split
    · exact hBound _ _ _
    · simp
  have hZero ν b j n (h : ν∉lags n) : F ν b j n=0 := by
    exact if_neg (fun H => h (mem_filter.mpr ⟨H.1,⟨j,H.2⟩⟩))
  have hNonzero ν b j n (h : F ν b j n≠0) : ν∈S ∧ f ν j n≠0 := by
    by_cases H : ν∈S ∧ A ν j n
    · exact ⟨H.1,H.2.2.2⟩
    · exact (h (if_neg H)).elim
  have hEq (ν : ℕ) (hν : ν∈S) (b : ℕ) (j : ℤ) (hj : j∈J ν) (n : ℤ) :
      F ν b j n=(if (P:ℝ)^(w+0.00012) < ((rationalLabel ν j).den:ℝ) then f ν j n else 0) := by
    by_cases hf : f ν j n=0
    · simp [F,hf]
    · simp [F,hν,A,hj,hf]
  have H := rational_large_lags_one_arc (R:=R) cls i lags label center F hP hU hD hw hw' hC hD'
    hν hden hNear' hF hZero (fun ν b n j _ k _ hj hk =>
      hSingle ν (hNonzero ν b j n hj).1 n j k (hNonzero ν b j n hj).2 (hNonzero ν b k n hk).2)
  refine le_trans (le_of_eq ?_) H
  congr 1
  refine sum_congr rfl (fun ν hν => sum_congr rfl (fun b _ => congrArg norm ?_))
  exact sum_congr rfl (fun j hj => sum_congr rfl (fun n _ => (hEq ν hν b j hj n).symm))

end KAM.III