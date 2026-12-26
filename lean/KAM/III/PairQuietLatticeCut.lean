import KAM.III.PairQuietNewJet

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Slow
open scoped ComplexConjugate

def latticeRows (U J : ℕ) := (Wiener.indices (J/U)).erase 0

def timesIndex (U : ℕ) (hU : 0 < U) : ℤ ↪ ℤ :=
  ⟨fun i => i*(U:ℤ),fun i j h => mul_right_cancel₀ (by exact_mod_cast hU.ne') h⟩

@[simp] theorem timesIndex_apply (U : ℕ) (hU : 0 < U) (n : ℤ) :
    timesIndex U hU n = n*(U:ℤ) := rfl

theorem latticeRows_mem {U J : ℕ} {n : ℤ} :
    n ∈ latticeRows U J ↔ n ≠ 0 ∧ n.natAbs ≤ J/U := by
  rw [latticeRows,Finset.mem_erase,Wiener.mem_indices]

theorem latticeRows_map {U J : ℕ} (hU : 0 < U) {i : ℤ} :
    i ∈ (latticeRows U J).map (timesIndex U hU) ↔ i ≠ 0 ∧ (U:ℤ) ∣ i ∧ i.natAbs ≤ J := by
  have hU' : (U:ℤ) ≠ 0 := by exact_mod_cast hU.ne'
  rw [Finset.mem_map]
  constructor
  · rintro ⟨n,hn,rfl⟩
    obtain ⟨hn₀,hn₁⟩ := latticeRows_mem.mp hn
    exact ⟨mul_ne_zero hn₀ hU',⟨n,mul_comm ..⟩,
      by exact (Int.natAbs_mul n (U:ℤ)).trans_le ((Nat.le_div_iff_mul_le hU).mp hn₁)⟩
  · rintro ⟨h₀,⟨n,rfl⟩,hJ⟩
    refine ⟨n,latticeRows_mem.mpr ⟨fun h => h₀ (by rw [h,mul_zero]),?_⟩,mul_comm ..⟩
    rw [Nat.le_div_iff_mul_le hU]
    rw [Int.natAbs_mul,Int.natAbs_natCast,mul_comm] at hJ
    exact hJ

theorem latticeRows_card (U J : ℕ) : (latticeRows U J).card ≤ 2*(J/U)+1 := by
  refine (Finset.card_erase_le).trans ?_
  rw [Wiener.indices,Int.card_Icc]
  omega

theorem latticeRow_energy {U J : ℕ} (hU : 0 < U) {A : ℝ} {f : Seq}
    (hE : Energy 0 f A) :
    ∑ n ∈ latticeRows U J, ‖f (n*(U:ℤ))‖^2 ≤ 2*A^2 := by
  have h := hE.2 ((latticeRows U J).map (timesIndex U hU))
  rw [Finset.sum_map] at h
  simpa only [timesIndex_apply,mass,weight_real,one_mul] using h

def latticeRetained (U J : ℕ) : Set ℤ := {i | i ≠ 0 ∧ (U:ℤ) ∣ i ∧ i.natAbs ≤ J}

theorem lattice_truncated_eval {U J : ℕ} (hU : 0 < U) (f : Seq) (x : ℝ) :
    eval ((latticeRetained U J).indicator f) x =
      ∑ n ∈ latticeRows U J, wave (n*(U:ℤ)) x * f (n*(U:ℤ)) := by
  classical
  unfold eval
  rw [tsum_eq_sum (s := (latticeRows U J).map (timesIndex U hU)),Finset.sum_map]
  · apply Finset.sum_congr rfl
    intro n hn
    have hs : timesIndex U hU n ∈ latticeRetained U J := (latticeRows_map hU).mp
      (Finset.mem_map.mpr ⟨n,hn,rfl⟩)
    rw [Set.indicator_of_mem hs,timesIndex_apply,mul_comm]
  · intro i hi
    rw [Set.indicator_of_notMem (show i ∉ latticeRetained U J from fun he => hi ((latticeRows_map hU).mpr he)),zero_mul]

theorem lattice_jet_remainder {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω) (b : Bool)
    {v f : Seq} (he : inverseEquation b ω v=f) {J : ℕ} {A : ℝ} (hE : Energy 0 f A)
    (hB : ∀ n : ℤ, n.natAbs ≤ J/u.q → |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hs : ∀ n : ℤ, n.natAbs ≤ J/u.q → 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1)
    (x : ℝ) :
    ‖(u.q:ℂ)⁻¹*eval ((latticeRetained u.q J).indicator (D v)) x -
      (((u.q:ℝ)*ω-u.p:ℝ):ℂ)⁻¹*eval ((latticeRetained u.q J).indicator f) x‖^2 ≤
      (Real.pi^2*(J/u.q:ℕ))^2*((2*(J/u.q)+1:ℕ):ℝ)*(2*A^2) := by
  have hU : 0 < u.q := by exact_mod_cast u.qpos
  let S := latticeRows u.q J
  simp_rw [lattice_truncated_eval hU]
  have he' := lattice_one_more hw u b he S (fun n hn => (latticeRows_mem.mp hn).1)
    (fun n hn => hB n (latticeRows_mem.mp hn).2) (fun n hn => hs n (latticeRows_mem.mp hn).2) x
  refine he'.trans (mul_le_mul ?_ (latticeRow_energy hU hE)
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) (by positivity))
  calc
    _ ≤ ∑ n ∈ S, (Real.pi^2*(J/u.q:ℕ))^2 := by
      apply Finset.sum_le_sum
      intro n hn
      have h := (latticeRows_mem.mp hn).2
      have hh : |(n:ℝ)| ≤ (J/u.q:ℕ) := by
        rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast]
        exact Nat.cast_le.mpr h
      exact pow_le_pow_left₀ (mul_nonneg (sq_nonneg _) (abs_nonneg _))
        (mul_le_mul_of_nonneg_left hh (sq_nonneg _)) _
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_comm]
      exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (latticeRows_card _ _)) (sq_nonneg _)

end KAM.III.History
