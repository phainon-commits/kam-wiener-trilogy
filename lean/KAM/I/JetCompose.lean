import KAM.I.JetHorner
import KAM.I.JetExp

/-! The finite force decomposition gives a one-parameter jet of its composition. -/
noncomputable section
namespace KAM.I.Jet
open Strip

def waveCoeff (f : Seq) (a : Coeffs) (n : ℕ) (k : ℤ) : Coeffs :=
  fun j => conv (spike k (f k)) (expCoeff (mode k • a) 0 n j)

def composition (s : Finset ℤ) (f : Seq) (a : Coeffs) (n : ℕ) : Coeffs :=
  ∑ k ∈ s, waveCoeff f a n k

def Supported (s : Finset ℤ) (f : Seq) : Prop := ∀ i, i ∉ s → f i = 0

theorem Supported.mem {s : Finset ℤ} {f : Seq} (hf : Supported s f) (ρ : ℝ) : Mem ρ f := by
  apply summable_of_ne_finset_zero (s := s)
  intro i hi
  simp [mass,hf i hi]

theorem compose_sum {s : Finset ℤ} {f : Seq} (hf : Supported s f) (u : Seq) :
    compose f u = ∑ k ∈ s, compTerm f u k := by
  funext j
  rw [Finset.sum_apply,compose,series]
  apply tsum_eq_sum
  intro i hi
  simp only [compTerm,spike_conv,hf i hi,zero_mul]

theorem Expansion.compose {n : ℕ} {ρ : ℝ} {a : Coeffs} {F : Family}
    (h : Expansion ρ n F a) (hp : 0 ≤ ρ) (ha : a 0 = 0)
    {s : Finset ℤ} {f : Seq} (hf : Supported s f) :
    Expansion ρ n (fun z => Strip.compose f (F z)) (composition s f a n) := by
  have hc (k : ℤ) : Expansion ρ n (fun z => compTerm f (F z) k) (waveCoeff f a n k) :=
    ((h.scale (mode k)).exponential hp (by simp [ha])).left (mem_spike _ _ _) hp
  apply (expansion_sum s _ _ hc).congr
  funext z
  rw [compose_sum hf,Finset.sum_apply]

theorem composition_factor {n : ℕ} {ρ : ℝ} {a : Coeffs} (hp : 0 ≤ ρ)
    (ha : a 0 = 0) (hm : ∀ j, j ≤ n → Mem ρ (a j))
    {s : Finset ℤ} {f : Seq} (hf : Supported s f) :
    ∃ G : Family, Bounded ρ G ∧ ∀ z, 0 < z → z ≤ 1 →
      Strip.compose f (horner (n+1) a z) =
        horner n (composition s f a n) z + (z:ℂ)^n • G z :=
  ((horner_expansion (n := n+1) (a := a)
    (fun i hi => hm i (Nat.le_of_lt_succ hi))).drop.compose hp ha hf).remainder

end KAM.I.Jet
