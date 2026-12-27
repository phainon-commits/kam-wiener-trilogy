import KAM.Supplement.JetPath

/-! Exact budgets of a real Fourier prefix and its two linear responses. -/
noncomputable section
namespace KAM.Supplement
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III
open Wiener (X proj)

def jetMass (G : X) (q : ℕ) : ℝ := 2 * ‖Jet.unpack r G q‖

def jetATerm (ω : ℝ) (G : X) (j : ℕ) : ℝ :=
  jetMass G (j+1) * (chord ω (j+1:ℕ))⁻¹ ^ 2

def jetA (ω : ℝ) (G : X) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, jetATerm ω G j

def jetB (ω : ℝ) (G : X) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, (j+1:ℝ) * jetMass G (j+1) * (chord ω (j+1:ℕ))⁻¹ ^ 2

def jetCTerm (ω : ℝ) (G : X) (j : ℕ) : ℝ :=
  (j+1:ℝ) * jetMass G (j+1) * (chord ω (j+1:ℕ))⁻¹

def jetC (ω : ℝ) (G : X) (N : ℕ) : ℝ :=
  ∑ j ∈ Finset.range N, jetCTerm ω G j

theorem jetMass_nonneg (G : X) (q : ℕ) : 0 ≤ jetMass G q := by
  unfold jetMass
  positivity

theorem jetATerm_nonneg (ω : ℝ) (G : X) (j : ℕ) : 0 ≤ jetATerm ω G j :=
  mul_nonneg (jetMass_nonneg _ _) (sq_nonneg _)

theorem jetCTerm_nonneg (ω : ℝ) (G : X) (j : ℕ) : 0 ≤ jetCTerm ω G j :=
  mul_nonneg (mul_nonneg (by positivity) (jetMass_nonneg _ _))
    (inv_nonneg.mpr (norm_nonneg _))

theorem jetA_nonneg (ω : ℝ) (G : X) (N : ℕ) : 0 ≤ jetA ω G N := by
  exact Finset.sum_nonneg (fun _ _ => jetATerm_nonneg _ _ _)

theorem jetC_nonneg (ω : ℝ) (G : X) (N : ℕ) : 0 ≤ jetC ω G N := by
  exact Finset.sum_nonneg (fun _ _ => jetCTerm_nonneg _ _ _)

theorem jetA_mono (ω : ℝ) (G : X) : Monotone (jetA ω G) := by
  intro n m hnm
  unfold jetA
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
    (fun _ _ _ => jetATerm_nonneg _ _ _)

theorem jetC_mono (ω : ℝ) (G : X) : Monotone (jetC ω G) := by
  intro n m hnm
  unfold jetC
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hnm)
    (fun _ _ _ => jetCTerm_nonneg _ _ _)

theorem jetStep_unpack (G : X) (n : ℕ) (i : ℤ) :
    Jet.unpack r (jetStep G n) i = if i.natAbs = n+1 then Jet.unpack r G i else 0 := by
  rw [jetStep,map_sub,Pi.sub_apply]
  change Wiener.coeff (Wiener.weight r) (proj (n+1) G) i -
    Wiener.coeff (Wiener.weight r) (proj n G) i = _
  rw [Wiener.coeff_proj,Wiener.coeff_proj]
  by_cases h : i.natAbs = n+1
  · simp [h,Jet.unpack]
  · rw [if_neg h]
    have he : i.natAbs ≤ n+1 ↔ i.natAbs ≤ n := by omega
    simp [he]

theorem jetStep_sum (G : X) (n : ℕ) (w : ℤ → ℝ)
    (hw : w (-((n+1:ℕ):ℤ)) = w (n+1:ℕ)) :
    (∑' i, w i * ‖Jet.unpack r (jetStep G n) i‖) = w (n+1:ℕ) * jetMass G (n+1) := by
  let q : ℤ := (n+1:ℕ)
  have hq : 0 < q := by dsimp [q]; positivity
  have hp : q.natAbs = n+1 := Int.natAbs_natCast _
  have hn : (-q).natAbs = n+1 := (Int.natAbs_neg q).trans hp
  rw [tsum_eq_sum (s := {q,-q})]
  · rw [Finset.sum_pair (by omega : q ≠ -q),jetStep_unpack,jetStep_unpack,
      if_pos hp,if_pos hn,(Jet.unpack_real r G).2 q,Complex.norm_conj]
    change _ + w (-q) * _ = _
    rw [show w (-q) = w q from hw]
    unfold jetMass
    change w q * ‖Jet.unpack r G q‖ + w q * ‖Jet.unpack r G q‖ =
      w q * (2 * ‖Jet.unpack r G q‖)
    ring
  · intro i hi
    have hne : i.natAbs ≠ n+1 := by
      intro he
      have hm : i = q ∨ i = -q := by dsimp [q]; omega
      exact hi (by simpa using hm)
    rw [jetStep_unpack,if_neg hne,norm_zero,mul_zero]

theorem jetStep_source (G : X) (n : ℕ) :
    size (2/((n+1:ℕ):ℝ)) (Jet.unpack r (jetStep G n)) =
      Real.exp (4*Real.pi) * jetMass G (n+1) := by
  unfold size mass
  rw [jetStep_sum G n (Strip.weight (2/((n+1:ℕ):ℝ))) (weight_neg _ _)]
  congr 1
  unfold Strip.weight
  rw [Int.cast_natCast,abs_of_nonneg (by positivity)]
  congr 1
  field_simp
  ring

theorem jetStep_mass_norm (G : X) (n : ℕ) :
    ‖jetStep G n‖ = ((n+1:ℕ):ℝ)^r * jetMass G (n+1) := by
  rw [Jet.unpack_norm]
  unfold Wiener.size
  rw [jetStep_sum G n (Wiener.weight r) (Wiener.weight_neg _ _),
    Wiener.weight_of_nat (Nat.succ_pos n)]

theorem jet_proj_zero (G : X) : proj 0 G = 0 := by
  apply Subtype.ext
  apply lp.ext
  funext i
  rw [Wiener.proj_apply]
  by_cases hi : i = 0
  · simp [hi,G.property.1]
  · have hh : ¬i.natAbs ≤ 0 := by omega
    simp [hh]

theorem jetMass_sum (G : X) (N : ℕ) :
    (∑ j ∈ Finset.range N, ((j+1:ℕ):ℝ)^r * jetMass G (j+1)) = ‖proj N G‖ := by
  induction N with
  | zero => simp [jet_proj_zero]
  | succ n ih =>
    rw [Finset.sum_range_succ,ih,← jetStep_mass_norm]
    have h := Wiener.proj_sum n (proj (n+1) G)
    have hp : proj n (proj (n+1) G) = proj n G := by
      apply Subtype.ext
      apply lp.ext
      funext i
      simp only [Wiener.proj_apply]
      split_ifs <;> try rfl
      omega
    simpa only [hp,jetStep] using h

end KAM.Supplement
