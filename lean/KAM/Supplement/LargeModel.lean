import KAM.Supplement.JetBudget
import KAM.Supplement.SlopePhase
import KAM.I.NewtonReal

/-! Exact masses of the two derivative models after a symmetric Fourier cut. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)
open Filter Topology Real

open scoped Classical ComplexConjugate

def jetBTerm (ω : ℝ) (G : X) (j : ℕ) : ℝ :=
  (j+1:ℝ) * jetMass G (j+1) * (chord ω (j+1:ℕ))⁻¹ ^ 2

def modelTerm (edge : Bool) (ω : ℝ) (G : X) (j : ℕ) : ℝ :=
  if edge then jetCTerm ω G j else jetBTerm ω G j

def modelSlope (edge : Bool) (ω : ℝ) (G : X) : Strip.Seq :=
  D (if edge then solveMinus ω (Jet.unpack r G) else flat ω (Jet.unpack r G))

def clipSlope (A : ℕ → Prop) (v : Strip.Seq) : Strip.Seq :=
  fun i => if A i.natAbs then v i else 0

def dropped (edge : Bool) (ω : ℝ) (G : X) (N : ℕ) (A : ℕ → Prop) : ℝ :=
  ∑ j ∈ Finset.range N, if A (j+1) then 0 else modelTerm edge ω G j

lemma model_real (edge : Bool) (ω : ℝ) (G : X) : RealSeq (modelSlope edge ω G) := by
  have hf := (Jet.unpack_real r G).2
  apply RealSeq.differentiated
  split
  · exact hf.solved_minus ω
  · exact (hf.solved_minus ω).solved_plus ω

lemma model_zero (edge : Bool) (ω : ℝ) (G : X) : modelSlope edge ω G 0 = 0 := by
  simp [modelSlope,D,Coeff.diagonal_apply,mode]

lemma model_support (edge : Bool) (ω : ℝ) {G : X} {i : ℤ}
    (h : G.val i = 0) : modelSlope edge ω G i = 0 := by
  have hu : Jet.unpack r G i = 0 := by
    change G.val i / _ = 0
    rw [h,zero_div]
  by_cases hi : i = 0
  · subst i
    exact model_zero _ _ _
  apply norm_eq_zero.mp
  simp only [modelSlope, D, Coeff.diagonal_apply, norm_mul]
  split
  · change ‖mode i‖ * ‖inverse true ω (Jet.unpack r G) i‖ = _
    rw [inverse_norm _ _ _ hi, hu, norm_zero, mul_zero, mul_zero]
  · rw [flat_norm, hu, norm_zero, mul_zero, mul_zero]

lemma model_pair (edge : Bool) (ω : ℝ) (G : X) (j : ℕ) :
    2 * ‖modelSlope edge ω G (j+1:ℕ)‖ = 2 * π * modelTerm edge ω G j := by
  have hn : ((j+1:ℕ) : ℤ) ≠ 0 := by positivity
  have he : |(((j+1:ℕ):ℤ):ℝ)| = (j:ℝ) + 1 := by
    rw [Int.cast_natCast, abs_of_nonneg (by positivity), Nat.cast_add, Nat.cast_one]
  simp only [modelSlope, D, Coeff.diagonal_apply, norm_mul, norm_mode,he]
  cases edge
  · simp only [modelTerm, Bool.false_eq_true, if_false, jetBTerm, jetMass, flat_norm]
    ring
  · change 2 * (2 * π * (j+1:ℝ) * ‖inverse true ω (Jet.unpack r G) (j+1:ℕ)‖) = _
    rw [inverse_norm _ _ _ hn]
    simp only [modelTerm, if_true, jetCTerm, jetMass]
    ring

lemma clip_real (A : ℕ → Prop) {v : Strip.Seq} (hv : RealSeq v) : RealSeq (clipSlope A v) := by
  intro i
  simp only [clipSlope, Int.natAbs_neg, hv i]
  split <;> simp

lemma symmetric_partial {v : Strip.Seq} (hv : RealSeq v) (hz : v 0 = 0) (N : ℕ) :
    (∑ i ∈ Wiener.indices N, ‖v i‖) =
      ∑ j ∈ Finset.range N, 2 * ‖v (j+1:ℕ)‖ := by
  induction N with
  | zero =>
    have he : Wiener.indices 0 = {0} := by
      ext i
      simp
    simp [he,hz]
  | succ n ih =>
    let q : ℤ := (n+1:ℕ)
    have hp : 0 < q := by unfold q; positivity
    have hq : q.natAbs = n+1 := Int.natAbs_natCast _
    have he : Wiener.indices (n+1) = insert q (insert (-q) (Wiener.indices n)) := by
      ext i
      simp only [Wiener.mem_indices, Finset.mem_insert]
      omega
    rw [he,Finset.sum_insert (by simp only [Finset.mem_insert,Wiener.mem_indices]; omega),
      Finset.sum_insert (by simp [hq]), ih, Finset.sum_range_succ,hv,Complex.norm_conj]
    unfold q
    ring

lemma symmetric_norm {v : Strip.Seq} {N : ℕ} (hv : RealSeq v) (hz : v 0 = 0)
    (hc : ∀ i : ℤ, N < i.natAbs → v i = 0) :
    (∑' i : ℤ, ‖v i‖) = ∑ j ∈ Finset.range N, 2 * ‖v (j+1:ℕ)‖ := by
  rw [tsum_eq_sum (s := Wiener.indices N) (fun i hi => by
    rw [hc i (not_le.mp (mt (Wiener.mem_indices N i).mpr hi)),norm_zero])]
  exact symmetric_partial hv hz N

lemma projected_cut {G : X} {N : ℕ} (hp : proj N G = G) {i : ℤ} (hi : N < i.natAbs) :
    G.val i = 0 := by
  rw [← hp,Wiener.proj_apply,if_neg (not_le.mpr hi)]

lemma mem_from_cut {v : Strip.Seq} {N : ℕ} (h : ∀ i : ℤ, N < i.natAbs → v i = 0) :
    Mem 0 v := by
  refine summable_of_ne_finset_zero (s := Wiener.indices N) ?_
  intro i hi
  simp [mass,h i (not_le.mp (mt (Wiener.mem_indices N i).mpr hi))]

lemma model_cut (edge : Bool) (ω : ℝ) {G : X} {N : ℕ} (hp : proj N G = G)
    (i : ℤ) (hi : N < i.natAbs) : modelSlope edge ω G i = 0 :=
  model_support _ _ (projected_cut hp hi)

lemma model_mass (edge : Bool) (ω : ℝ) {G : X} {N : ℕ} (hp : proj N G = G) :
    (∑' i, ‖modelSlope edge ω G i‖) =
      2 * π * (if edge then jetC ω G N else jetB ω G N) := by
  rw [symmetric_norm (model_real edge ω G) (model_zero edge ω G) (model_cut edge ω hp)]
  simp_rw [model_pair]
  rw [← Finset.mul_sum]
  cases edge <;> rfl

end KAM.Supplement
