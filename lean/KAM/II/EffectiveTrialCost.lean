import KAM.II.EffectiveSolverCost

/-! Cost of the padded observation and the two competitors. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I
open Wiener (X indices)
open scoped ComplexConjugate
variable {W d e N m D b L : ℕ} {A : Set ℝ} {M : Store} {f g : Data → X}

theorem Batch.real_scale (h : Batch W A M W d (rows f)) (hw : 2 ≤ W)
    {x : Data → ℝ} (k : Fast W A M e (fun p => (x p : ℂ))) :
    Batch W A M W (max e d + 2) (rows (fun p => x p • f p)) := by
  have eq : rows (fun p => x p • f p) = (fun p => (x p:ℂ) • rows f p) := by
    funext p i
    change x p • rows f p i = (x p:ℂ) * rows f p i
    exact Complex.real_smul
  rw [eq]
  exact h.scale k hw

theorem mark_cost (hw : 2 ≤ W) (hd : D ≤ W^b) (j : Fin (2*D+1)) :
    Fast W A M (b+7) (fun _ => (mark j:ℂ)) := by
  have hj : j.val ≤ W^(b+1) := (show j.val ≤ D+D by omega).trans (enlarge_sum hw hd hd)
  simp only [mark,Complex.ofReal_sub,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one]
  exact (((natural hw hj).op (natural hw hd) hw .div).op (cheap W 0 .one) hw .sub).raise hw
    (by omega)

theorem phase_cost (hw : 2 ≤ W) (hd : D ≤ W^b) (j : Phase D) :
    Fast W A M (b+18) (fun _ => phase j) := by
  have hs : Fast W A M (b+11) (fun _ => square j) := by
    have he : square j = (mark j.1:ℂ) + (mark j.2:ℂ) * Complex.I := by
      apply Complex.ext <;> simp [square]
    rw [he]
    exact ((mark_cost hw hd j.1).op
      ((mark_cost hw hd j.2).op (cheap W 0 .imag) hw .mul) hw .add).raise hw (by omega)
  unfold phase radial
  by_cases hz : square j = 0
  · simp only [if_pos hz]
    exact cheap _ _ .one
  · simp only [if_neg hz]
    exact (((hs.norm hw).inv hw).op hs hw .mul).raise hw (by omega)

theorem cosine_cost (hw : 2 ≤ W) (hd : D ≤ W^b) (hl : L ≤ W) (j : Phase D) :
    Batch W A M W (b+23) (fun _ i => (cosine L (phase j) (phase_unit _)).val i) := by
  by_cases hp : 0 < L
  · constructor
    · intro p i hi
      rw [Wiener.mem_indices] at hi
      change (cosine L (phase j) (phase_unit _)).val i = 0
      rw [cosine_apply hp,if_neg (by omega),if_neg (by omega)]
    · intro i
      simp only [cosine_apply hp]
      have h := phase_cost (A:=A) (M:=M) hw hd j
      by_cases hi : i = L
      · simp only [if_pos hi]
        exact (h.op (two hw) hw .div).raise hw (by omega)
      · simp only [if_neg hi]
        by_cases hn : i = -(L:ℤ)
        · simp only [if_pos hn]
          exact ((h.conj hw).op (two hw) hw .div).raise hw (by omega)
        · simp only [if_neg hn]
          exact cheap _ _ .zero
  · simp only [cosine,dif_neg hp]
    exact ⟨fun _ _ _ => rfl,fun _ => cheap _ _ .zero⟩

def Time (M : Store) := (fun p => (p.t:ℂ)) ∈ M

theorem atom_cost (hw : 2 ≤ W) (ht : Time M) (hd : D ≤ W^b) (hn : N ≤ W) (j : Slot N D) :
    Batch W A M W (b+25) (rows (fun p => atom p.t j)) := by
  have h := cosine_cost (A:=A) (M:=M) hw hd (Nat.le_of_lt_succ j.1.isLt |>.trans hn) j.2.2
  have z : Fast W A M (b+23) (fun p => ((p.t*j.2.1.val/D:ℝ):ℂ)) := by
    simp only [Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
    have hj := (Nat.le_of_lt_succ j.2.1.isLt).trans hd
    exact (((cheap W 0 (.read ht)).op (natural hw hj) hw .mul).op
      (natural hw hd) hw .div).raise hw (by omega)
  exact Batch.real_scale (f:=fun _ => cosine j.1.val (phase j.2.2) (phase_unit _))
    (x:=fun p => p.t*j.2.1.val/D) h hw z |>.raise hw (by omega)

theorem low_cost (hw : 2 ≤ W) (ht : Time M) (hd : D ≤ W^b) (hn : N ≤ W)
    (hm : m ≤ W) (u : Grid N D m W) :
    Batch W A M W (b+27) (rows (fun p => u.low p.t)) := by
  have he : rows (fun p => u.low p.t) = fun p => ∑ i : Fin m, rows (fun q => atom q.t (u.1 i)) p := by
    funext p j
    simp only [rows,Grid.low,force,Submodule.coe_sum,lp.coeFn_sum,Finset.sum_apply]
  rw [he]
  have hc : (Finset.univ : Finset (Fin m)).card ≤ W^1 := by simpa using hm
  exact (Batch.sum (a:=fun i => rows (fun q => atom q.t (u.1 i))) hw hc
    (fun i _ => atom_cost hw ht hd hn (u.1 i))).raise hw (by omega)

theorem trial_cost (hw : 2 ≤ W) (ht : Time M) (hd : D ≤ W^b) (hn : N ≤ W)
    (hm : m ≤ W) (u : Grid N D m W) {z : ℝ} (hz : Fast W A M 2 (fun _ => (z:ℂ))) :
    Batch W A M W (b+42) (rows (fun p => trial p.t (u.low p.t) u.high z)) := by
  have h := low_cost (A:=A) hw ht hd hn hm u
  have k : Batch W A M W (b+23) (rows (fun _ => u.high)) :=
    cosine_cost hw hd (Nat.le_of_lt_succ u.2.1.isLt) u.2.2
  have h₁ := Batch.norm hw h (by simp : W ≤ W^1)
  have h₂ : Fast W A M (b+38) (fun p => ((z*(p.t-‖u.low p.t‖):ℝ):ℂ)) := by
    simp only [Complex.ofReal_mul,Complex.ofReal_sub]
    exact (hz.op ((cheap W 0 (.read ht)).op h₁ hw .sub) hw .mul).raise hw (by omega)
  exact (h.add (Batch.real_scale (x:=fun p => z*(p.t-‖u.low p.t‖)) k hw h₂) hw).raise hw
    (by omega)

end KAM.II.Effective.Arithmetic
