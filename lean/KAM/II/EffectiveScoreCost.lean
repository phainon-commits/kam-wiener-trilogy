import KAM.II.EffectiveTrialCost

/-! Root and comparison costs, including invalid grid points. -/
noncomputable section
namespace KAM.II.Effective.Arithmetic
open KAM.I Strip
variable {W d N m D b : ℕ} {A : Set ℝ} {M : Store} {r s τ : ℝ}

def exponents (r s : ℝ) : Set ℝ := {r,s,-(r-s)}
def inputs (τ r s : ℝ) := initial (r-s = 2*τ)
def perPoint (τ r s : ℝ) := mesh τ r s + 2*steps τ r s + 240

theorem supplied (τ r s : ℝ) : Time (inputs τ r s) ∧ Knows (inputs τ r s) := by
  simp [Time,Knows,inputs,initial]

theorem score_cost (hw : 2 ≤ W) (hn : N ≤ W) (hm : m ≤ W)
    (τ r s : ℝ) (u : Grid N (W^mesh τ r s) m W) :
    Fast W (exponents r s) (inputs τ r s) (perPoint τ r s)
      (fun p => (value (solver p.ω τ r s W) p.t u : ℂ)) := by
  let b := mesh τ r s
  let d := b+42+2*steps τ r s+182
  let T := fun (z : ℝ) (p : Data) =>
    solver p.ω τ r s W (trial p.t (u.low p.t) u.high z)
  obtain ⟨ht,hk⟩ := supplied τ r s
  have h₁ : Fast W (exponents r s) (inputs τ r s) 2 (fun _ => ((1:ℝ):ℂ)) := by
    rw [Complex.ofReal_one]
    exact cheap _ _ .one
  have h₂ : Fast W (exponents r s) (inputs τ r s) 2 (fun _ => ((-1:ℝ):ℂ)) := by
    rw [Complex.ofReal_neg,Complex.ofReal_one]
    exact (cheap W 0 .one).neg hw
  have ht' (z : ℝ) (hz : Fast W (exponents r s) (inputs τ r s) 2 (fun _ => (z:ℂ))) :
      Batch W (exponents r s) (inputs τ r s) (W^2) d (rows (T z)) :=
    Batch.solver (r:=r) (s:=s) hw hk
      (trial_cost (z:=z) hw ht (le_refl (W^b)) hn hm u hz)
      (by simp [exponents]) (by simp [exponents]) τ
  have hu := (ht' 1 h₁).sub (ht' (-1) h₂) hw
  have hv := Batch.norm (f:=fun p => T 1 p - T (-1) p) hw hu (le_refl (W^2))
  have hc : Fast W (exponents r s) (inputs τ r s) (d+11)
      (fun p => (sample (solver p.ω τ r s W) p.t (u.low p.t) u.high:ℂ)) := by
    simp only [sample,Complex.ofReal_div,Complex.ofReal_ofNat]
    exact (hv.op (two hw) hw .div).raise hw (by omega)
  by_cases hi : N < u.2.1.val
  · have hl := low_cost (A:=exponents r s) hw ht (le_refl (W^b)) hn hm u
    have hg := (cheap W 0 (.read ht)).op (Batch.norm hw hl (by simp : W ≤ W^1)) hw .sub
    have hs := hc.op hg hw .gate
    simp only [Complex.sub_re,Complex.ofReal_re,sub_nonneg] at hs
    simp only [value,hi,and_true,apply_ite Complex.ofReal,Complex.ofReal_zero]
    exact hs.raise hw (by unfold perPoint d b;omega)
  · simp only [value,hi,and_false,if_false,Complex.ofReal_zero]
    exact cheap _ _ .zero

theorem scan_cost (hw : 2 ≤ W) (hk : Knows M) (ha : -(r-s) ∈ A) (N b : ℕ) :
    Fast W A M (2*b+16) (fun p => (scan p.ω (r-s) N (W^b):ℂ)) := by
  have hq (q : ℕ) (hq : q ∈ Finset.range (W^b+1)) :
      Fast W A M (b+12) (fun p => ((if N < q then K p.ω (r-s) q else 0 : ℝ):ℂ)) := by
    by_cases hi : N < q
    · have he := Nat.le_of_lt_succ (Finset.mem_range.mp hq)
      have hc := ((wave_cost (A:=A) (b:=b) hw hk (i:=q) (by simpa using he)).op
        (cheap W 0 .one) hw .sub).norm hw
      have hc' := (fixed hw ha (by omega : 0 < q) he).op (hc.op hc hw .mul) hw .div
      simp only [if_pos hi,K,chord,symbol,Complex.ofReal_div,pow_two,Complex.ofReal_mul]
      exact hc'.raise (e:=b+12) hw (by omega)
    · simp only [if_neg hi,Complex.ofReal_zero]
      exact cheap _ _ .zero
  have hh : (Finset.range (W^b+1)).card ≤ W^(b+1) := by simpa using spare hw b
  exact (Fast.maximum (f:=fun q p => if N < q then K p.ω (r-s) q else 0)
    hw hh (by simp) hq).raise hw (by omega)

theorem baseline_cost (hw : 2 ≤ W) (ha : 2*τ ≤ r-s) (N : ℕ) :
    Fast W (exponents r s) (inputs τ r s) (2*scanExponent τ (r-s)+16)
      (fun p => (baseline p.ω τ (r-s) N W p.R : ℂ)) := by
  by_cases h : 2*τ < r-s
  · simp only [baseline,if_pos h]
    exact scan_cost hw (supplied τ r s).2 (by simp [exponents]) N _
  · simp only [baseline,if_neg h]
    exact cheap _ _ (.read (Or.inr ⟨le_antisymm (le_of_not_gt h) ha,rfl⟩))

def exponent (τ r s : ℝ) :=
  4*(mesh τ r s+2) + perPoint τ r s + 2*scanExponent τ (r-s) + 30

theorem answer_cost (hw : 2 ≤ W) (hn : N+1 ≤ W) (hm : m ≤ N) (ha : 2*τ ≤ r-s) :
    Fast W (exponents r s) (inputs τ r s) (exponent τ r s * (m+1))
      (fun p => (answer p.ω τ r s N m W p.t p.R:ℂ)) := by
  have hg := grid_bound hw hn (mesh τ r s) m
  have hf := Fast.maximum (A:=exponents r s) (M:=inputs τ r s)
    (s:=Finset.univ) (f:=fun (u : Grid N (W^mesh τ r s) m W) p =>
      value (solver p.ω τ r s W) p.t u) (b:=4*(mesh τ r s+2)*(m+1))
      hw (by simpa using hg) Finset.univ_nonempty
      (fun u _ => score_cost hw (by omega) (by omega) τ r s u)
  have ht := cheap W 0 (Cost.read (A:=exponents r s) (M:=inputs τ r s) (supplied τ r s).1)
  have hb := ht.op (baseline_cost hw ha N) hw .mul
  have hz := ((hb.op hf hw .greater).op ht hw .div)
  simp only [← Complex.ofReal_mul,Complex.ofReal_re] at hz
  simp only [answer,output,estimate,maximum,Complex.ofReal_div]
  apply hz.raise hw
  unfold exponent
  rw [add_mul,add_mul,add_mul]
  have aux (x : ℕ) : x ≤ x*(m+1) := Nat.le_mul_of_pos_right x (by omega)
  have := aux (perPoint τ r s)
  have := aux (2*scanExponent τ (r-s))
  have := aux 30
  omega

end KAM.II.Effective.Arithmetic
