import KAM.III.PairQuietInverse
import KAM.III.PairQuietField

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Flow

def retainedOff (U J : ℕ) : Set ℤ := {i | ¬ (U:ℤ)∣i ∧ i.natAbs ≤ J}
def scaledSource (U : ℕ) (f : Seq) (i : ℤ) : ℂ :=
  ((1+|(i:ℝ)|/U : ℝ):ℂ)*f i

theorem scaled_source_mass {U : ℕ} (h : 0 < U) (ρ : ℝ) (f : Seq) (i : ℤ) :
    mass ρ (scaledSource U f) i = mass ρ f i + (1/(2*Real.pi*U))*mass ρ (D f) i := by
  have hP := Real.pi_pos
  have hU : (0:ℝ) < U := Nat.cast_pos.mpr h
  have ht : 0 ≤ 1+|(i:ℝ)|/U := by positivity
  rw [mass,scaledSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht,
    mass,mass,D,Coeff.diagonal_apply,norm_mul,norm_mode]
  field_simp

theorem scaled_source_energy {U : ℕ} (h : 0 < U) {ρ A B : ℝ} {f : Seq}
    (hf : Energy ρ f A) (hdf : Energy ρ (D f) B) :
    Energy ρ (scaledSource U f) (2*(A+(1/(2*Real.pi*U))*B)) := by
  let c := (1:ℝ)/(2*Real.pi*U)
  have hP := Real.pi_pos
  have hc : 0 < c := by unfold c; positivity
  change Energy ρ (scaledSource U f) (2*(A+c*B))
  refine ⟨by have := hf.1; have := hdf.1; positivity,?_⟩
  intro S
  simp_rw [scaled_source_mass h]
  have he (i : ℤ) : (mass ρ f i+c*mass ρ (D f) i)^2 ≤
      2*((mass ρ f i)^2+c^2*(mass ρ (D f) i)^2) := by
    nlinarith only [sq_nonneg (mass ρ f i-c*mass ρ (D f) i)]
  refine (Finset.sum_le_sum (fun i _ => he i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum]
  have h₁ := mul_le_mul_of_nonneg_left (hdf.2 S) (sq_nonneg c)
  have h₂ := hf.2 S
  have h₃ := mul_nonneg hf.1 (mul_nonneg hc.le hdf.1)
  nlinarith only [h₁,h₂,h₃,sq_nonneg A,sq_nonneg (c*B)]

theorem inverse_retained_off {ω ρ A B : ℝ} (u : CF.Pair ω) {J : ℕ} {f : Seq}
    (hJ : (J:ℝ) ≤ (u.Q:ℝ)/2) (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2)
    (hf : Energy ρ f A) (hdf : Energy ρ (D f) B) (b : Bool) :
    let w := (retainedOff u.q J).indicator (inverse b ω f)
    Mem ρ w ∧ size ρ w ≤
      (16*(2*Real.pi)*Real.sqrt bucketEnergy)*((u.q:ℝ)*A+B/(2*Real.pi)) := by
  let W := fun i : ℤ => (chord ω i)⁻¹*(1+|(i:ℝ)|/u.q)⁻¹
  let C := 4*(u.q:ℝ)*(2*Real.pi)*Real.sqrt bucketEnergy
  have hq : 0 < u.q := by exact_mod_cast u.qpos
  have hEn : 0 ≤ bucketEnergy := tsum_nonneg fun _ => by positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hSz {i : ℤ} (hi : i ∈ retainedOff u.q J) : |(i:ℝ)| ≤ (u.Q:ℝ)/2 := by
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
    exact (Nat.cast_le.mpr hi.2).trans hJ
  have hE := scaled_source_energy hq hf hdf
  have hb (S : Finset ℤ) (hs : ∀ i ∈ S, i ∈ retainedOff u.q J) :
      ∑ i ∈ S, (W i)^2 ≤ C^2 := by
    have hh := off_lattice_scaled_energy u S (fun i hi => ⟨(hs i hi).1,hSz (hs i hi)⟩) hQ
    refine hh.trans_eq ?_
    unfold C
    simp only [mul_pow,Real.sq_sqrt hEn]
    ring
  have hu := hE.of_bound (σ:=0) (S:=retainedOff u.q J) hC W hb (u:=(retainedOff u.q J).indicator (inverse b ω f))
    (by
      intro i hi
      have hh : i ≠ 0 := fun h₀ => hi.1 (h₀.symm ▸ dvd_zero _)
      rw [sub_zero,mass,Set.indicator_of_mem hi,inverse_norm _ _ _ hh]
      have h : mass ρ (scaledSource u.q f) i = (1+|(i:ℝ)|/u.q)*weight ρ i*‖f i‖ := by
        have hc : 0 ≤ 1+|(i:ℝ)|/u.q := by positivity
        rw [mass,scaledSource,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
        ring
      rw [h]
      unfold W
      have hc : 0 < 1+|(i:ℝ)|/u.q := by positivity
      field_simp [hc.ne']
      rfl)
    (fun i hi => Set.indicator_of_notMem hi _)
  refine ⟨by simpa only [sub_zero] using hu.1,?_⟩
  refine (show size ρ _ ≤ _ from by simpa only [sub_zero] using hu.2).trans_eq ?_
  unfold C
  have hπ := Real.pi_pos
  field_simp
  ring

end KAM.III.History
