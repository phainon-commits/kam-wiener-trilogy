import KAM.III.ProfileCertificateData

/-! A finite matrix implementation of the exact rational elimination. -/
namespace KAM.III.Profile.Certificate

def read (a : List (List ℚ)) (i j : ℕ) : ℚ :=
  (a[i]?.getD [])[j]?.getD 0

def tabulate (n : ℕ) (a : ℕ → ℕ → ℚ) : List (List ℚ) :=
  List.ofFn fun (i : Fin n) => List.ofFn fun (j : Fin n) => a i j

theorem read_tabulate {n i j : ℕ} (hi : i < n) (hj : j < n) (a : ℕ → ℕ → ℚ) :
    read (tabulate n a) i j = a i j := by
  simp [read,tabulate,hi,hj]

def pivotFloor : ℚ := 5646 / 10^11

/-- Store each matrix before recursing, allowing the rational entries to be reused. -/
def passes : ℕ → List (List ℚ) → Bool
  | 0, _ => true
  | n+1, a => decide (pivotFloor < read a 0 0) &&
      passes n (tabulate n (stepRat (read a)))

theorem passes_sound {n : ℕ} {a : List (List ℚ)} {b : ℕ → ℕ → ℚ}
    (hab : ∀ i < n, ∀ j < n, read a i j = b i j)
    (hp : passes n a = true) : PositivePivots n (fun i j => (b i j : ℝ)) := by
  induction n generalizing a b with
  | zero => constructor
  | succ n ih =>
    simp only [passes,Bool.and_eq_true,decide_eq_true_eq] at hp
    apply PositivePivots.succ
    · have hf : 0 < pivotFloor := by norm_num [pivotFloor]
      rw [hab 0 (Nat.zero_lt_succ n) 0 (Nat.zero_lt_succ n)] at hp
      exact_mod_cast hf.trans hp.1
    · have h := ih (a:=tabulate n (stepRat (read a))) (b:=stepRat b) ?_ hp.2
      · simpa only [stepRat_cast] using h
      · intro i hi j hj
        rw [read_tabulate hi hj]
        simp only [stepRat,hab (i+1) (Nat.succ_lt_succ hi) (j+1) (Nat.succ_lt_succ hj),
          hab (i+1) (Nat.succ_lt_succ hi) 0 (Nat.zero_lt_succ n),
          hab 0 (Nat.zero_lt_succ n) (j+1) (Nat.succ_lt_succ hj),
          hab 0 (Nat.zero_lt_succ n) 0 (Nat.zero_lt_succ n)]

theorem form_nonneg_of_passes (hp : passes 30 (tabulate 30 form) = true) (x : ℕ → ℝ) :
    0 ≤ quadratic 30 (fun i j => (form i j : ℝ)) x := by
  exact quadratic_nonneg (passes_sound (fun _ hi _ hj => read_tabulate hi hj form) hp)
    (fun i j => congrArg (fun v : ℚ => (v : ℝ)) (form_symmetric i j)) x

end KAM.III.Profile.Certificate



