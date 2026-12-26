import KAM.III.PairQuietDivisor
import KAM.III.LatticeFiber
import Mathlib.Analysis.PSeries

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

theorem euclidean_cell_spacing {q : ℕ} (hq : 0 < q) {i j : ℤ}
    (h : i/(q:ℤ)=j/(q:ℤ)) : |((i-j:ℤ):ℝ)| < (q:ℝ) := by
  have hh := Lattice.bucket_span hq h
  have he : ((i-j).natAbs:ℝ)=|((i-j:ℤ):ℝ)| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs]
  rw [← he]
  exact Nat.cast_lt.mpr hh

theorem off_lattice_energy {ω : ℝ} (u : CF.Pair ω) (S : Finset ℤ)
    (hS : ∀ i ∈ S, ¬(u.q:ℤ) ∣ i ∧ |(i:ℝ)| ≤ (u.Q:ℝ)/2)
    (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2) :
    (∑ i ∈ S, ((chord ω i)⁻¹)^2) ≤
      ((S.image fun i => i/(u.q:ℤ)).card:ℝ)* (4*((u.q:ℝ)*(2*Real.pi))^2) := by
  classical
  let g := fun i : ℤ => i/(u.q:ℤ)
  let f := fun i : ℤ => ((chord ω i)⁻¹)^2
  change (∑ i ∈ S, f i) ≤ ((S.image g).card:ℝ)* (4*((u.q:ℝ)*(2*Real.pi))^2)
  rw [← Finset.sum_fiberwise_of_maps_to (g:=g) (fun _ h => Finset.mem_image_of_mem _ h) f]
  rw [← nsmul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  exact off_lattice_block_cost u _ (fun i h => hS i (Finset.mem_filter.mp h).1)
    (fun i hi j hj => euclidean_cell_spacing (by exact_mod_cast u.qpos)
      ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hj).2.symm)) hQ

theorem finite_inverse_eval {ω : ℝ} (u : CF.Pair ω) (S : Finset ℤ)
    (hS : ∀ i ∈ S, ¬(u.q:ℤ) ∣ i ∧ |(i:ℝ)| ≤ (u.Q:ℝ)/2)
    (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2) (f : Seq) (x : ℝ) :
    ‖∑ i ∈ S, wave i x * ((symbol ω i)⁻¹*f i)‖^2 ≤
      (((S.image fun i => i/(u.q:ℤ)).card:ℝ)* (4*((u.q:ℝ)*(2*Real.pi))^2)) *
        (∑ i ∈ S, ‖f i‖^2) := by
  have h := norm_sum_le S (fun i => wave i x * ((symbol ω i)⁻¹*f i))
  simp only [norm_mul,wave_real,one_mul,norm_inv] at h
  simp_rw [show ∀ i : ℤ, ‖symbol ω i‖=chord ω i from fun _ => rfl] at h
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  exact (Finset.sum_mul_sq_le_sq_mul_sq S (fun i => (chord ω i)⁻¹) (fun i => ‖f i‖)).trans
    (mul_le_mul_of_nonneg_right (off_lattice_energy u S hS hQ)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _))

def bucketEnergy : ℝ := ∑' j : ℤ, ((1+|(j:ℝ)|)^2)⁻¹

theorem bucket_summable : Summable (fun j : ℤ => ((1+|(j:ℝ)|)^2)⁻¹) := by
  apply Summable.of_nat_of_neg
  all_goals
    have h := (summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv (p := 2)).2 (by norm_num))
    simpa only [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) _),
      Nat.cast_add,Nat.cast_one, add_comm (1:ℝ)] using h

theorem scaled_bucket_weight {q : ℕ} (hq : 0 < q) (i : ℤ) :
    (1+|(i:ℝ)| /q)⁻¹ ≤ 2*(1+|(Lattice.bucket q i:ℝ)|)⁻¹ := by
  let j := Lattice.bucket q i
  let e := i%(q:ℤ)
  have hq' : (0:ℤ) < q := by exact_mod_cast hq
  have hq₀ : (0:ℝ) < q := Nat.cast_pos.mpr hq
  have he₀ : 0 ≤ (e:ℝ) := by exact_mod_cast Int.emod_nonneg i hq'.ne'
  have he₁ : (e:ℝ) ≤ q := by exact_mod_cast (Int.emod_lt_of_pos i hq').le
  have hEq : (i:ℝ)=(e:ℝ)+(q:ℝ)*(j:ℝ) := by
    exact_mod_cast (Int.emod_add_mul_ediv i (q:ℤ)).symm
  have hJ : (q:ℝ)*|(j:ℝ)| ≤ |(i:ℝ)| +(q:ℝ) := by
    calc
      _ = |(q:ℝ)*(j:ℝ)| := by rw [abs_mul,abs_of_pos hq₀]
      _ = |(i:ℝ)-(e:ℝ)| := by congr 1; linarith only [hEq]
      _ ≤ |(i:ℝ)|+|(e:ℝ)| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg he₀]; exact add_le_add_right he₁ _
  have hj : |(j:ℝ)| ≤ |(i:ℝ)|/q+1 := by
    have he : |(i:ℝ)|/(q:ℝ)+1=(|(i:ℝ)|+(q:ℝ))/(q:ℝ) := by field_simp
    rw [he,le_div_iff₀ hq₀]
    simpa only [mul_comm] using hJ
  have ha : (0:ℝ) < 1+|(i:ℝ)| /q := by positivity
  have hb : (0:ℝ) < 1+|(j:ℝ)| := by positivity
  rw [← div_eq_mul_inv,← one_div,div_le_div_iff₀ ha hb]
  linarith only [hj, div_nonneg (abs_nonneg (i:ℝ)) hq₀.le]

theorem off_lattice_scaled_energy {ω : ℝ} (u : CF.Pair ω) (S : Finset ℤ)
    (hS : ∀ i ∈ S, ¬(u.q:ℤ) ∣ i ∧ |(i:ℝ)| ≤ (u.Q:ℝ)/2)
    (hQ : (u.q:ℝ) ≤ (u.Q:ℝ)/2) :
    (∑ i ∈ S, ((chord ω i)⁻¹*(1+|(i:ℝ)| /u.q)⁻¹)^2) ≤
      16*((u.q:ℝ)*(2*Real.pi))^2 * bucketEnergy := by
  classical
  let g := Lattice.bucket u.q
  let f := fun i : ℤ => ((chord ω i)⁻¹*(1+|(i:ℝ)| /u.q)⁻¹)^2
  change (∑ i ∈ S, f i) ≤ _
  rw [← Finset.sum_fiberwise_of_maps_to (g:=g) (fun _ h => Finset.mem_image_of_mem _ h) f]
  let D := (4*((u.q:ℝ)*(2*Real.pi))^2)
  have hD : 0 ≤ D := by unfold D; positivity
  calc
    _ ≤ ∑ j ∈ S.image g, (2*(1+|(j:ℝ)|)⁻¹)^2 * D := by
      apply Finset.sum_le_sum
      intro j hj
      let t := S.filter fun i => g i=j
      have ht : (∑ i ∈ t, ((chord ω i)⁻¹)^2) ≤ D :=
        off_lattice_block_cost u t (fun i hi => hS i (Finset.mem_filter.mp hi).1)
          (fun i hi k hk => euclidean_cell_spacing (by exact_mod_cast u.qpos)
            ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)) hQ
      calc
        _ ≤ ∑ i ∈ t, (2*(1+|(j:ℝ)|)⁻¹)^2 * ((chord ω i)⁻¹)^2 := by
          apply Finset.sum_le_sum
          intro i hi
          have h := scaled_bucket_weight (by exact_mod_cast u.qpos) i
          rw [show Lattice.bucket u.q i=j from (Finset.mem_filter.mp hi).2] at h
          unfold f
          rw [mul_comm,mul_pow]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h 2) (sq_nonneg _)
        _ ≤ _ := by rw [← Finset.mul_sum]; exact mul_le_mul_of_nonneg_left ht (sq_nonneg _)
    _ = 16*((u.q:ℝ)*(2*Real.pi))^2 *
        (∑ j ∈ S.image g, ((1+|(j:ℝ)|)^2)⁻¹) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_pow,inv_pow]
      unfold D
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (bucket_summable.sum_le_tsum _ (fun _ _ => by positivity)) (by positivity)

end KAM.III.History
