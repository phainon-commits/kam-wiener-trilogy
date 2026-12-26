import KAM.I.FormalPhysicalTail

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem physicalTail_mono {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    {x y : ℝ} (hxy : x ≤ y) : physicalTail ω τ y ≤ physicalTail ω τ x := by
  unfold physicalTail tailProfile
  have hcut : max 1 ⌈x⌉₊ ≤ max 1 ⌈y⌉₊ := max_le_max_left _ (Nat.ceil_mono hxy)
  have hne : (Set.image (kernelWeight (Strip.wave 1 ω) (2*τ)) (Set.Ici (max 1 ⌈y⌉₊))).Nonempty := ⟨_,⟨_,Set.mem_Ici.mpr le_rfl,rfl⟩⟩
  apply csSup_le hne
  rintro _ ⟨q,hq,rfl⟩
  exact weight_le_tailProfile _ _ _ q (hcut.trans hq) (dioph_kernelWeight_bounded hγ hd)

theorem physicalTail_eq_phi {ω τ γ : ℝ} (hγ : 0 < γ) (hd : Strip.dioph ω τ γ) {x : ℝ}
    (hx : 1 ≤ x) : physicalTail ω τ x=Strip.phi ω (2*τ) x := by
  have hk : BddAbove (Set.range (Strip.K ω (2*τ))) := by
    rw [Strip.K_kernel]
    exact dioph_kernelWeight_bounded hγ hd
  apply le_antisymm
  · unfold physicalTail tailProfile
    have hne : (Set.image (kernelWeight (Strip.wave 1 ω) (2*τ)) (Set.Ici (max 1 ⌈x⌉₊))).Nonempty :=
      ⟨_,⟨_,Set.mem_Ici.mpr le_rfl,rfl⟩⟩
    apply csSup_le hne
    rintro _ ⟨q,hq,rfl⟩
    have hq' : x ≤ (q : ℝ) := Nat.ceil_le.mp ((le_max_right _ _).trans hq)
    rw [← Strip.K_kernel]
    exact Strip.le_phi hk hq'
  · unfold Strip.phi
    apply ciSup_le
    intro q
    split_ifs with hq
    · rw [Strip.K_kernel]
      exact weight_le_tailProfile _ _ _ q
        (max_le ((by exact_mod_cast (hx.trans hq) : 1 ≤ q)) (Nat.ceil_le.mpr hq))
        (dioph_kernelWeight_bounded hγ hd)
    · exact physicalTail_nonneg hγ hd _

theorem physicalTop_tail_bound {ω τ γ : ℝ} (hτ : 0 ≤ τ) (hγ : 0 < γ)
    (hd : Strip.dioph ω τ γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (k : Fin n → ℤ),
      ‖physicalTop ω (rotationUnit_nonresonant hd hγ) k‖ ≤
        C*physicalTail ω τ (largestMode k)*∏ i : Fin n, Wiener.weight (labelExponent τ n) (k i) := by
  obtain ⟨C,hC,h⟩ := physical_tail_kernel hτ hγ hd n
  refine ⟨C,hC,?_⟩
  intro k
  unfold physicalTop
  split_ifs with hk
  · simpa only [Wiener.weight, max_eq_right (mode_abs_one (hk _))] using h k _ hk _
  · rw [norm_zero]
    exact mul_nonneg (mul_nonneg hC (physicalTail_nonneg hγ hd _))
      (Finset.prod_nonneg (fun i _ => (Wiener.weight_pos _ _).le))

theorem weightedKernelTerm_tail_bound {ω τ s γ : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ)
    (hd : Strip.dioph ω τ γ) (n : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (f : Fin n → Wiener.L1) (k : Fin n → ℤ),
      ‖weightedKernelTerm τ s ω (rotationUnit_nonresonant hd hγ) f k‖ ≤
        C*physicalTail ω τ (largestMode k)*∏ i : Fin n, ‖f i (k i)‖ := by
  obtain ⟨B,hB,h⟩ := physicalTop_tail_bound hτ hγ hd n
  let N := ((n : ℝ)+1)^s
  have hN : 0 ≤ N := Real.rpow_nonneg (by positivity) _
  refine ⟨N*B,mul_nonneg hN hB,?_⟩
  intro f k
  have hh := weightedKernelTerm_of_bound hs (rotationUnit_nonresonant hd hγ) f k
    (B*physicalTail ω τ (largestMode k)) (mul_nonneg hB (physicalTail_nonneg hγ hd _)) (h k)
  simpa only [mul_assoc] using hh

end KAM.I.Coeff.Laurent
