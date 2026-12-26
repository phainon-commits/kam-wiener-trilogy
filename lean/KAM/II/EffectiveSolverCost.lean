import KAM.II.EffectiveAdvance
import KAM.II.EffectiveAccuracy

/-! Interface between the coefficient arrays and the real, weighted chart. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
open Wiener (X indices)
open scoped ComplexConjugate
variable {W K d b : ℕ} {A : Set ℝ} {M : Store} {f : Data → X} {r s τ : ℝ}

def rows (f : Data → X) : Rows := fun p i => (f p).val i

theorem weight (hw : 2 ≤ W) (hr : r ∈ A) {i : ℤ} (hi : i.natAbs ≤ W^b) :
    Fast W A M (b+1) (fun _ => (Wiener.weight r i:ℂ)) := by
  by_cases hz : i = 0
  · simp only [hz,Wiener.weight,Int.cast_zero,abs_zero,max_eq_left zero_le_one,Real.one_rpow,
      Complex.ofReal_one]
    exact cheap _ _ .one
  have hp : 0 < i.natAbs := by omega
  have he : Wiener.weight r i = (i.natAbs:ℝ)^r := by
    rw [← Wiener.weight_of_nat hp]
    rcases le_total 0 i with h|h
    · rw [show (i.natAbs:ℤ) = i by omega]
    · rw [show (i.natAbs:ℤ) = -i by omega,Wiener.weight_neg]
  rw [he]
  exact fixed hw hr hp hi

theorem Batch.norm (hw : 2 ≤ W) (h : Batch W A M K d (rows f)) (hk : K ≤ W^b) :
    Fast W A M (b+2+(d+2+1)) (fun p => (‖f p‖ : ℂ)) := by
  have he (p : Data) : (‖f p‖:ℂ) = ∑ i ∈ indices K, (‖rows f p i‖:ℂ) := by
    change (‖(f p).val‖:ℂ) = _
    rw [Wiener.norm_eq,tsum_eq_sum (s:=indices K),Complex.ofReal_sum]
    · rfl
    · intro i hi
      change ‖rows f p i‖ = 0
      rw [h.support p i hi,norm_zero]
  simp only [he]
  exact Fast.sum (f:=fun i p => (‖rows f p i‖:ℂ)) hw (count_rows hw hk)
    (fun i _ => (h.entry i).norm hw)

theorem Batch.node (hw : 2 ≤ W) (h : Batch W A M W d (rows f)) (hr : r ∈ A)
    {j : ℕ} (hj : j ≤ W^b) (i : ℤ) :
    Fast W A M (d+b+10) (fun p => Jet.unpack r (Effective.node (W^b) j (f p)) i) := by
  have he (p : Data) : Jet.unpack r (Effective.node (W^b) j (f p)) i =
      ((j:ℂ)/((W^b:ℕ):ℂ)) * rows f p i / (Wiener.weight r i:ℂ) := by
    change (((j:ℝ)/(W^b:ℕ)) • rows f p i) / _ = _
    rw [Complex.real_smul,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_natCast]
  simp only [he]
  by_cases hi : i ∈ indices W
  · have hm := (natural (A:=A) (M:=M) hw hj).op (natural hw (le_refl (W^b))) hw .div
    have h₁ := weight (A:=A) (M:=M) (b:=1) hw hr (i:=i)
      (by simpa using (Wiener.mem_indices _ _).mp hi)
    exact ((hm.op (h.entry i) hw .mul).op h₁ hw .div).raise hw (by omega)
  · simp only [h.support _ _ hi,mul_zero,zero_div]
    exact cheap _ _ .zero

theorem Batch.track (hw : 2 ≤ W) (hm : Knows M) (h : Batch W A M W d (rows f))
    (hr : r ∈ A) (b : ℕ) :
    Batch W A M (W^2) (d+2*b+170)
      (fun p => Effective.track p.ω r W (W^2) (W^2) (W^b) (f p) (W^b)) := by
  let u := fun j (p : Data) => Effective.track p.ω r W (W^2) (W^2) (W^b) (f p) j
  have aux := Batch.loop (A:=A) (M:=M) u (fun _ => W^2) hw (le_refl (W^b))
    (b:=2) (d:=d+b+10+152) (fun _ _ => le_rfl)
  refine (aux ?_ ?_).raise hw (by omega)
  · exact ⟨fun _ _ _ => rfl,fun _ => cheap _ _ .zero⟩
  · intro j hj M' hM prev
    exact Batch.advance (F:=fun p => Jet.unpack r (Effective.node (W^b) (j+1) (f p)))
      hw (hM hm) prev (Batch.node hw (h.lift hM) hr hj)

theorem chart_row {v : Strip.Seq} (hv : Jet.Supported (indices K) v) (s : ℝ) (i : ℤ) :
    Fit.chart s v i = (Wiener.weight s i:ℂ) * v i := by
  have hm : Wiener.Mem (Wiener.weight s) v := by
    apply summable_of_ne_finset_zero (s:=indices K)
    intro i hi
    simp [hv i hi]
  have he := Fit.chart_coeff s (Wiener.pack (Wiener.weight_pos s) hm)
  rw [Wiener.coeff_pack] at he
  rw [he]
  rfl

theorem Batch.package {v : Rows} (hw : 2 ≤ W) (h : Batch W A M (W^2) d v) (hs : s ∈ A) :
    Batch W A M (W^2) (d+12) (rows (fun p => Wiener.realProj (Fit.chart s (v p)))) := by
  let a := fun p i => Fit.chart s (v p) i
  have zero (p : Data) (i : ℤ) (hi : i ∉ indices (W^2)) : a p i = 0 := by
    simp [a,chart_row (h.support p),h.support p i hi]
  have cost (i : ℤ) : Fast W A M (d+5) (fun p => a p i) := by
    by_cases hi : i ∈ indices (W^2)
    · simp only [a,chart_row (h.support _)]
      exact ((weight hw hs ((Wiener.mem_indices _ _).mp hi)).op (h.entry i) hw .mul).raise hw
        (by omega)
    · simp only [zero _ _ hi]
      exact cheap _ _ .zero
  constructor
  · intro p i hi
    have hn : -i ∉ indices (W^2) := by simpa using hi
    change Wiener.symmRow (Fit.chart s (v p)) i = 0
    simp [Wiener.symmRow,show Fit.chart s (v p) i = 0 from zero p i hi,
      show Fit.chart s (v p) (-i) = 0 from zero p (-i) hn]
  · intro i
    by_cases hi : i = 0
    · simp only [rows,Wiener.realProj_apply,Wiener.symmRow,if_pos hi]
      exact cheap _ _ .zero
    · simp only [rows,Wiener.realProj_apply,Wiener.symmRow,if_neg hi]
      exact (((cost i).op ((cost (-i)).conj hw) hw .add).op (two hw) hw .div).raise hw
        (by omega)

theorem Batch.solver (hw : 2 ≤ W) (hm : Knows M) (h : Batch W A M W d (rows f))
    (hr : r ∈ A) (hs : s ∈ A) (τ : ℝ) :
    Batch W A M (W^2) (d+2*steps τ r s+182)
      (rows (fun p => Effective.solver p.ω τ r s W (f p))) :=
  Batch.package hw (Batch.track hw hm h hr (steps τ r s)) hs

end KAM.II.Effective.Arithmetic
