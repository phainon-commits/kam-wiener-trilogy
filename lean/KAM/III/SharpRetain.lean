import KAM.III.SharpSpare

/-! A uniform bound for all the omitted rows of a real column. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

def ticket (ω : ℝ) (L : ℕ) (F : Strip.Seq) (i : ℤ) :=
  4*Real.pi^2*(L:ℝ)^(-r)*‖flat ω F i‖

def InBand (L : ℕ) (δ : ℝ) (i : ℤ) := |(i:ℝ)-L| ≤ δ*L

def Retain (ω : ℝ) (L : ℕ) (F : Strip.Seq) (δ G : ℝ) : Prop :=
  ∀ s : Finset ℤ, (∀ i ∈ s, InBand L δ i) → ∑ i ∈ s, ticket ω L F i ≤ G

theorem ticket_nn (ω : ℝ) (L : ℕ) (F : Strip.Seq) (i : ℤ) : 0 ≤ ticket ω L F i := by
  unfold ticket
  positivity

theorem retain_sum (h : SparsePairs hw) (reg : Shell.Regime ω 2 1 C r)
    (hf : ‖f‖ ≤ Shell.small 2 C r) (ht : ‖f‖ ≤ 1) (he : proj L f = f)
    (hp : 0 < P) (hP : P ≤ N+1) (hN : N < L) (hm : PrefixMajorant ω L M r)
    {G : ℝ} (hg : Retain ω L (carrier (L:ℤ) (axis ω r 0 f)) (widthCost P ‖proj N f‖) G) :
    Bound (fun _ => 1) (flat ω (carrier (L:ℤ) (axis ω r 0 f)))
      (G/(4*Real.pi^2*(L:ℝ)^(-r))+M^2*decayFactor*(spare*(P:ℝ)^(-0.0045:ℝ))) := by
  classical
  intro s
  have hl := Nat.zero_lt_of_lt hN
  let p := InBand L (widthCost P ‖proj N f‖)
  let F := carrier (L:ℤ) (axis ω r 0 f)
  simp only [one_mul]
  rw [← Finset.sum_filter_add_sum_filter_not s p]
  apply add_le_add
  · apply (le_div_iff₀ (by positivity)).mpr
    rw [mul_comm,Finset.mul_sum]
    exact hg _ (fun _ hi => (Finset.mem_filter.mp hi).2)
  have := spare_pos
  apply damped_mass hl hm _ (by positivity)
  intro i hi
  exact outer_mass h reg hf ht he hp hP hN i
    (le_of_not_ge (Finset.mem_filter.mp hi).2)

def omitCost := 4*Real.pi^2*prefactor*(decayFactor*spare+flattenCost*Bands.D 1)

theorem omitCost_pos : 0 < omitCost := by
  exact mul_pos (mul_pos (by positivity) prefactor_pos)
    (add_pos (mul_pos decayFactor_pos spare_pos) (mul_pos flattenCost_pos (Bands.D_pos 1)))

end KAM.III.Sharp
