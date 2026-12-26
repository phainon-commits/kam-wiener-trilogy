import KAM.I.JetExpand
import KAM.I.JetFourier

/-! The shifted exponential series supplies the analytic remainder at every
finite depth, without differentiating or bounding formal derivatives. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def shiftedTerm (d : ℕ) (f : Seq) (j : ℕ) : Seq :=
  ((↑(d+j).factorial : ℂ)⁻¹) • power f j

def shiftedExp (d : ℕ) (f : Seq) := series (shiftedTerm d f)

def expCoeff (a : Coeffs) (d : ℕ) : ℕ → Coeffs
  | 0 => 0
  | n+1 => fun
    | 0 => spike 0 ((d.factorial:ℂ)⁻¹)
    | j+1 => mulCoeff (shift a) (expCoeff a (d+1) n) j

variable {ρ : ℝ} {f : Seq}

theorem shifted_majorant (hf : Mem ρ f) (hp : 0 ≤ ρ) (d : ℕ) :
    (∀ j, Mem ρ (shiftedTerm d f j)) ∧ (Summable fun j => size ρ (shiftedTerm d f j)) ∧
      (∑' j, size ρ (shiftedTerm d f j)) ≤ Real.exp (size ρ f) := by
  obtain ⟨_,hs,he⟩ := hf.exp_majorant hp
  have h (j : ℕ) : size ρ (shiftedTerm d f j) ≤ size ρ (expTerm f j) := by
    have hm := (hf.power_bound hp j).1
    rw [shiftedTerm,expTerm,(hm.scale _).2,(hm.scale _).2,norm_inv,norm_inv,
      Complex.norm_natCast,Complex.norm_natCast]
    rw [← one_div,← one_div]
    exact mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity)
      (show (j.factorial:ℝ) ≤ ↑(d+j).factorial by
        exact_mod_cast Nat.factorial_le (Nat.le_add_left j d)))
      (size_nonneg _ _)
  have H := Summable.of_nonneg_of_le (fun j => size_nonneg _ _) h hs
  exact ⟨fun j => ((hf.power_bound hp j).1.scale _).1, H,(H.tsum_le_tsum h hs).trans he⟩

theorem shifted_bound (hf : Mem ρ f) (hp : 0 ≤ ρ) (d : ℕ) :
    Mem ρ (shiftedExp d f) ∧ size ρ (shiftedExp d f) ≤ Real.exp (size ρ f) := by
  obtain ⟨hm,hs,he⟩ := shifted_majorant hf hp d
  obtain ⟨h1,h2⟩ := series_bound hm hs
  exact ⟨h1,h2.trans he⟩

theorem shifted_step (hf : Mem ρ f) (hp : 0 ≤ ρ) (d : ℕ) :
    shiftedExp d f = spike 0 ((d.factorial:ℂ)⁻¹) + conv f (shiftedExp (d+1) f) := by
  obtain ⟨hm,hs,_⟩ := shifted_majorant hf hp d
  obtain ⟨hm',hs',_⟩ := shifted_majorant hf hp (d+1)
  have h₁ := mem_spike ρ 0 ((d.factorial:ℂ)⁻¹)
  have h₂ := (hf.product (shifted_bound hf hp (d+1)).1 hp).1
  apply (shifted_bound hf hp d).1.eval_ext (h₁.add h₂).1 hp hp
  intro x
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
  have hsum : Summable (fun j => eval (shiftedTerm d f j) x) :=
    Summable.of_norm_bounded hs (fun j => (hm j).eval_bound hx)
  have hplus (g h : Seq) (hg : Mem ρ g) (hh : Mem ρ h) :
      eval (g+h) x = eval g x + eval h x := by
    simp only [eval,Pi.add_apply,add_mul]
    exact (hg.terms hx).of_norm.tsum_add (hh.terms hx).of_norm
  rw [hplus _ _ h₁ h₂,eval_spike,wave_zero_mode,mul_one,
    hf.eval_conv (shifted_bound hf hp (d+1)).1 hx]
  unfold shiftedExp
  rw [eval_series hm hs hx,eval_series hm' hs' hx,hsum.tsum_eq_zero_add,
    shiftedTerm,eval_scale,hf.eval_power hx,pow_zero,mul_one,Nat.add_zero,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro j
  rw [shiftedTerm,shiftedTerm,eval_scale,eval_scale,hf.eval_power hx,hf.eval_power hx,
    show d+1+j=d+(j+1) by omega,pow_succ]
  ring

theorem Expansion.exp_shift {n : ℕ} {F : Family} {a : Coeffs} (hf : Expansion ρ n F a)
    (hp : 0 ≤ ρ) (hz : a 0 = 0) (d : ℕ) :
    Expansion ρ n (fun z => shiftedExp d (F z)) (expCoeff a d n) := by
  induction n generalizing d with
  | zero =>
    obtain ⟨B,hB⟩ := hf.bounded
    refine .zero ⟨Real.exp B,?_⟩
    intro z h h1
    obtain ⟨hm,hb⟩ := hB z h h1
    have hr := shifted_bound hm hp d
    exact ⟨hr.1,hr.2.trans (Real.exp_le_exp.mpr hb)⟩
  | succ n ih =>
    have ht := ih hf.drop (d+1)
    have hmem := fun {z : ℝ} (h : 0 < z) (h1 : z ≤ 1) => hf.mem h h1
    cases hf with
    | step _ hG he =>
      refine .step (mem_spike _ _ _) (hG.product ht hp) ?_
      intro z h h1
      rw [shifted_step (hmem h h1) hp,he z h h1,hz,zero_add,scale_conv]
      rfl

theorem Expansion.exponential {n : ℕ} {F : Family} {a : Coeffs} (hf : Expansion ρ n F a)
    (hp : 0 ≤ ρ) (hz : a 0 = 0) :
    Expansion ρ n (fun z => expSeq (F z)) (expCoeff a 0 n) := by
  have he : shiftedExp 0 = expSeq := by
    funext g
    unfold shiftedExp expSeq
    congr 1
    funext i
    simp only [shiftedTerm,Nat.zero_add,expTerm]
  rw [← he]
  exact hf.exp_shift hp hz 0

end KAM.I.Jet
