import KAM.I.StripDifference
import KAM.I.StripComposition

/-! Taylor calculation with remainders bounded in analytic Wiener norm.
The coefficients belong to Fourier sequence space. -/
noncomputable section
namespace KAM.I.Jet
open Strip

abbrev Family := ℝ → Seq
abbrev Coeffs := ℕ → Seq

def shift (a : Coeffs) : Coeffs := fun i => a (i+1)

def Bounded (ρ : ℝ) (F : Family) : Prop :=
  ∃ B : ℝ, ∀ z : ℝ, 0 < z → z ≤ 1 → Mem ρ (F z) ∧ size ρ (F z) ≤ B

/-- Horner expansion through degree n-1, with a uniformly bounded last quotient. -/
inductive Expansion (ρ : ℝ) : ℕ → Family → Coeffs → Prop
  | zero {F a} : Bounded ρ F → Expansion ρ 0 F a
  | step {n F G a} : Mem ρ (a 0) → Expansion ρ n G (shift a) →
      (∀ z : ℝ, 0 < z → z ≤ 1 → F z = a 0 + (z:ℂ) • G z) →
      Expansion ρ (n+1) F a

def mulCoeff (a b : Coeffs) (j : ℕ) : Seq :=
  ∑ i ∈ Finset.range (j+1), conv (a i) (b (j-i))

@[simp] theorem mulCoeff_zero (a b : Coeffs) : mulCoeff a b 0 = conv (a 0) (b 0) := by
  simp [mulCoeff]

theorem mulCoeff_succ (a b : Coeffs) (j : ℕ) :
    mulCoeff a b (j+1) = conv (a 0) (b (j+1)) + mulCoeff (shift a) b j := by
  unfold mulCoeff
  rw [Finset.sum_range_succ',add_comm]
  simp [shift]

variable {ρ : ℝ} {n : ℕ} {F G : Family} {a b : Coeffs} {u : Seq}

theorem Bounded.add (hf : Bounded ρ F) (hg : Bounded ρ G) : Bounded ρ (F+G) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A+B,?_⟩
  intro z hz h1
  obtain ⟨ha,ha'⟩ := hA z hz h1
  obtain ⟨hb,hb'⟩ := hB z hz h1
  exact ⟨(ha.add hb).1,(ha.add hb).2.trans (add_le_add ha' hb')⟩

theorem Bounded.conv (hf : Bounded ρ F) (hg : Bounded ρ G) (hp : 0 ≤ ρ) :
    Bounded ρ (fun z => Strip.conv (F z) (G z)) := by
  obtain ⟨A,hA⟩ := hf
  obtain ⟨B,hB⟩ := hg
  refine ⟨A*B,?_⟩
  intro z hz h1
  obtain ⟨ha,ha'⟩ := hA z hz h1
  obtain ⟨hb,hb'⟩ := hB z hz h1
  exact ⟨(ha.product hb hp).1,(ha.product hb hp).2.trans
    (mul_le_mul ha' hb' (size_nonneg _ _) ((size_nonneg _ _).trans ha'))⟩

theorem norm_z {z : ℝ} (hz : 0 < z) : ‖(z:ℂ)‖ = z := by
  rw [Complex.norm_real,Real.norm_of_nonneg hz.le]

theorem Expansion.bounded (hf : Expansion ρ n F a) : Bounded ρ F := by
  induction hf with
  | zero hb => exact hb
  | @step m F G a ha _ he ih =>
    obtain ⟨B,hB⟩ := ih
    refine ⟨size ρ (a 0)+B,?_⟩
    intro z hz h1
    obtain ⟨hg,hg'⟩ := hB z hz h1
    obtain ⟨hs,hs'⟩ := hg.scale z
    rw [he z hz h1]
    refine ⟨(ha.add hs).1,(ha.add hs).2.trans (add_le_add le_rfl ?_)⟩
    rw [hs',norm_z hz]
    exact (mul_le_of_le_one_left (size_nonneg _ _) h1).trans hg'

theorem Expansion.mem (hf : Expansion ρ n F a) {z : ℝ} (hz : 0 < z) (h1 : z ≤ 1) :
    Mem ρ (F z) := by
  obtain ⟨_,h⟩ := hf.bounded
  exact (h z hz h1).1

theorem Expansion.drop (hf : Expansion ρ (n+1) F a) : Expansion ρ n F a := by
  induction n generalizing F a with
  | zero => exact .zero hf.bounded
  | succ n ih =>
    cases hf with
    | step h hg he => exact .step h (ih hg) he

theorem Expansion.add (hf : Expansion ρ n F a) (hg : Expansion ρ n G b) :
    Expansion ρ n (F+G) (a+b) := by
  induction n generalizing F G a b with
  | zero => exact .zero (hf.bounded.add hg.bounded)
  | succ n ih =>
    cases hf with
    | step h hF e =>
      cases hg with
      | step k hG f =>
        refine .step (h.add k).1 (ih hF hG) ?_
        intro z hz h1
        simp only [Pi.add_apply,e z hz h1,f z hz h1,smul_add]
        exact add_add_add_comm _ _ _ _

theorem Expansion.scale (hf : Expansion ρ n F a) (c : ℂ) :
    Expansion ρ n (c • F) (c • a) := by
  induction hf with
  | zero hb =>
    obtain ⟨B,hB⟩ := hb
    refine .zero ⟨‖c‖*B,?_⟩
    intro z hz h1
    obtain ⟨ha,ha'⟩ := hB z hz h1
    exact ⟨(ha.scale c).1,(ha.scale c).2.le.trans
      (mul_le_mul_of_nonneg_left ha' (norm_nonneg c))⟩
  | step h _ he ih =>
    refine .step (h.scale c).1 ih ?_
    intro z hz h1
    simp only [Pi.smul_apply,he z hz h1,smul_add]
    rw [smul_comm c (z:ℂ)]

theorem Expansion.left (hf : Expansion ρ n F a) (hu : Mem ρ u) (hp : 0 ≤ ρ) :
    Expansion ρ n (fun z => conv u (F z)) (fun j => conv u (a j)) := by
  induction hf with
  | zero hb => exact .zero (Bounded.conv (F := fun _ => u)
      ⟨size ρ u,fun _ _ _ => ⟨hu,le_rfl⟩⟩ hb hp)
  | step h hg he ih =>
    refine .step (hu.product h hp).1 ih ?_
    intro z hz h1
    rw [he z hz h1,conv_comm,add_conv (weight_pos ρ) (weight_add hp)
      h.summable (((hg.mem hz h1).scale z).1.summable) hu.summable,scale_conv]
    rw [conv_comm u,conv_comm u]

theorem Expansion.product (hf : Expansion ρ n F a) (hg : Expansion ρ n G b) (hp : 0 ≤ ρ) :
    Expansion ρ n (fun z => conv (F z) (G z)) (mulCoeff a b) := by
  induction n generalizing F G a b with
  | zero => exact .zero (hf.bounded.conv hg.bounded hp)
  | succ n ih =>
    have hd := hg.drop
    cases hf with
    | @step _ _ F' _ h hF e =>
      cases hg with
      | @step _ _ G' _ k hG f =>
        have ht := (hG.left h hp).add (ih hF hd)
        have hsh : shift (mulCoeff a b) = (fun j => conv (a 0) (shift b j)) +
            mulCoeff (shift a) b := by funext j; exact mulCoeff_succ a b j
        rw [← hsh] at ht
        refine .step (by rw [mulCoeff_zero]; exact (h.product k hp).1) ht ?_
        intro z hz h1
        have hg' := hd.mem hz h1
        rw [e z hz h1, add_conv (weight_pos ρ) (weight_add hp) h.summable
          (((hF.mem hz h1).scale z).1.summable) hg'.summable, scale_conv]
        have hl : conv (a 0) (G z) =
            conv (a 0) (b 0) + (z:ℂ) • conv (a 0) (G' z) := by
          rw [f z hz h1,conv_comm,add_conv (weight_pos ρ) (weight_add hp) k.summable
            (((hG.mem hz h1).scale z).1.summable) h.summable,scale_conv]
          rw [conv_comm (a 0),conv_comm (a 0)]
        simp only [hl,mulCoeff_zero,Pi.add_apply,smul_add,add_assoc]

end KAM.I.Jet
