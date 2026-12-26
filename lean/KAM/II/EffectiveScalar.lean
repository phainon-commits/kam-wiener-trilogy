import KAM.II.EffectiveTable
import KAM.I.NewtonReal
import KAM.I.Arithmetic

/-! Static integers and rotations, without variable transcendental functions. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
open scoped ComplexConjugate
variable {W d b : ℕ} {A : Set ℝ} {M : Store} {x : Signal}

theorem Fast.neg (h : Fast W A M d x) (hw : 2 ≤ W) :
    Fast W A M (d+2) (fun p => -x p) := by
  simpa using (cheap W 0 (Cost.zero (A:=A) (M:=M))).op h hw .sub

theorem Fast.inv (h : Fast W A M d x) (hw : 2 ≤ W) :
    Fast W A M (d+2) (fun p => (x p)⁻¹) := by
  simpa using (cheap W 0 (Cost.one (A:=A) (M:=M))).op h hw .div

theorem Fast.norm (h : Fast W A M d x) (hw : 2 ≤ W) :
    Fast W A M (d+2) (fun p => (‖x p‖:ℂ)) := by
  simpa using h.op (cheap W 0 .zero) hw .norm

theorem Fast.conj (h : Fast W A M d x) (hw : 2 ≤ W) :
    Fast W A M (d+2) (fun p => starRingEnd ℂ (x p)) := by
  simpa using h.op (cheap W 0 .zero) hw .conjLeft

theorem spare (hw : 2 ≤ W) (d : ℕ) : W^d+1 ≤ W^(d+1) := by
  simpa using combine hw d 0

theorem literal (hw : 2 ≤ W) {i : ℤ} (hi : i.natAbs ≤ W^b) :
    Fast W A M (b+1) (fun _ => (i:ℂ)) :=
  Cost.relax Set.Subset.rfl ((Nat.add_le_add hi (le_refl 1)).trans (spare hw b)) (.integer _)

theorem natural (hw : 2 ≤ W) {i : ℕ} (hi : i ≤ W^b) :
    Fast W A M (b+1) (fun _ => (i:ℂ)) := by
  simpa using literal (A:=A) (M:=M) (i:=(i:ℤ)) hw (b:=b) (by simpa using hi)

theorem fixed (hw : 2 ≤ W) {a : ℝ} (ha : a ∈ A) {i : ℕ} (hp : 0 < i)
    (hi : i ≤ W^b) : Fast W A M (b+1) (fun _ => ((i:ℝ)^a : ℝ)) :=
  Cost.relax Set.Subset.rfl ((Nat.add_le_add hi (le_refl 1)).trans (spare hw b)) (.fixed i hp ha)

theorem two (hw : 2 ≤ W) : Fast W A M 2 (fun _ => 2) := by
  simpa using natural (A:=A) (M:=M) (b:=1) (i:=2) hw (by simpa using hw)

theorem mode_cost (hw : 2 ≤ W) {i : ℤ} (hi : i.natAbs ≤ W^b) :
    Fast W A M (b+10) (fun _ => mode i) := by
  have a := (two (A:=A) (M:=M) hw).op (cheap W 0 .pi) hw .mul
  have z := (a.op (literal hw hi) hw .mul).op (cheap W 0 .imag) hw .mul
  simp only [mode,Complex.ofReal_mul,Complex.ofReal_ofNat,Complex.ofReal_intCast]
  exact z.raise hw (by omega)

def Knows (M : Store) := (fun p => wave 1 p.ω) ∈ M

theorem wave_cost (hw : 2 ≤ W) (hm : Knows M) {i : ℤ} (hi : i.natAbs ≤ W^b) :
    Fast W A M (b+2) (fun p => wave i p.ω) := by
  have h : Fast W A M b (fun p => wave (i.natAbs:ℤ) p.ω) := by
    simp only [wave_nat]
    exact Cost.relax Set.Subset.rfl (by simpa using hi) (Cost.power i.natAbs (.read hm))
  by_cases hp : 0 ≤ i
  · rw [show (i.natAbs:ℤ) = i by omega] at h
    exact h.raise hw (by omega)
  · have he : i = -(i.natAbs:ℤ) := by omega
    have z := h.conj hw
    simpa only [← wave_flip _ (Complex.conj_ofReal _),← he] using z

theorem wave_minus (i : ℤ) (ω : ℝ) : wave i (-ω : ℝ) = wave (-i) ω := by
  simp [wave,mode,mul_neg,neg_mul]

theorem Batch.unit (W K : ℕ) (A : Set ℝ) (M : Store) :
    Batch W A M K 0 (fun _ => Strip.unit) := by
  constructor
  · intro _ i hi
    have hk : i ≠ 0 := fun e => hi (by simp [e])
    simp [Strip.unit,spike,hk]
  · intro i
    unfold Strip.unit spike
    by_cases hi : i = 0
    · simp only [if_pos hi]
      exact cheap _ _ .one
    · simp only [if_neg hi]
      exact cheap _ _ .zero

theorem Batch.diag {f : Rows} {K e : ℕ} (h : Batch W A M K d f)
    (hw : 2 ≤ W) (a : Data → ℤ → ℂ)
    (ha : ∀ i : ℤ, i.natAbs ≤ K → Fast W A M e (fun p => a p i)) :
    Batch W A M K (max e d + 2) (fun p => Coeff.diagonal (a p) (f p)) := by
  have hs (p : Data) (i : ℤ) (hi : i ∉ Wiener.indices K) :
      Coeff.diagonal (a p) (f p) i = 0 := by
    change a p i * f p i = 0
    rw [h.support _ _ hi,mul_zero]
  refine ⟨hs,?_⟩
  intro i
  by_cases hi : i ∈ Wiener.indices K
  · exact (ha i ((Wiener.mem_indices _ _).mp hi)).op (h.entry i) hw .mul
  · simp only [hs _ _ hi]
    exact cheap _ _ .zero

end KAM.II.Effective.Arithmetic
