import KAM.I.FormalMarkedStep

namespace KAM.I.Coeff.Laurent

noncomputable def markedStepBudget (n : ℕ) (B V : ℝ) : ℝ :=
  let H := 1+V
  let A := finiteReciprocalBudget n (2^(2*n)*H*H)
  let C := finiteReciprocalBudget n A
  markedBudgetConstant n H A C * exponentialBudget n n B

theorem markedStepBudget_nonneg (n : ℕ) {B V : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) :
    0 ≤ markedStepBudget n B V := by
  let H : ℝ := 1+V
  have hH : 0 ≤ H := by dsimp [H]; positivity
  have hA := finiteReciprocalBudget_nonneg n (show 0 ≤ 2^(2*n)*H*H by positivity)
  have hC := finiteReciprocalBudget_nonneg n hA
  exact mul_nonneg (show 0 ≤ markedBudgetConstant n H _ _ by
    unfold markedBudgetConstant; dsimp only; positivity) (exponentialBudget_nonneg n n hB)

theorem coefficient_last_mark {n : ℕ} (S : Mask n) (u : Modes (Jet ℂ n))
    (v : Modes (Jet ℂ (n+1))) (j : ℤ) :
    (S.snoc true).coefficient
      ((scalarMap (liftLabel n) u + label (n+1) (Fin.last n) • v).coeff j) =
       (S.snoc false).coefficient (v.coeff j) := by
  rw [Algebra.smul_def, AddMonoidAlgebra.coeff_add,Finsupp.add_apply,scalarMap_coeff,
      scalar_single,AddMonoidAlgebra.coeff_single_mul_apply,neg_zero,zero_add,label_last]
  let x : TrivSqZeroExt (Jet ℂ n) (Jet ℂ n) := v.coeff j
  change S.coefficient ((TrivSqZeroExt.inl (u.coeff j) + TrivSqZeroExt.inr 1 * x).snd) =
    S.coefficient x.fst
  have he : (TrivSqZeroExt.inr (1 : Jet ℂ n) * x).snd = x.fst := by
    simp [TrivSqZeroExt.snd_mul, MulOpposite.smul_eq_mul_unop]
  rw [TrivSqZeroExt.snd_add,TrivSqZeroExt.snd_inl,he,zero_add]

/-- The estimate on a last-labelled coefficient is for the unique
actual solution and follows from the marked Jacobi inverse. -/
theorem FormalSolution.marked_rows {n : ℕ} {k : Fin (n+1) → ℤ} {z : ℂˣ} {a : ℂ}
    (hrot : ∀ j : ℤ, j ≠ 0 → (↑(z^j) : ℂ) ≠ 1) (hz : ‖(z : ℂ)‖=1)
    (ha : a ≠ 0) (hk : k (Fin.last n) ≠ 0)
    (old : FormalSolution z a n (fun i => k i.castSucc))
    (new : FormalSolution z a (n+1) k)
    (w : Fin (n+1) → ℝ) (hw : ∀ i, 0 ≤ w i)
    (B V M D E : ℝ) (hB : 0 ≤ B) (hV : 0 ≤ V) (hM : 1 ≤ M) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (hf : WeightedRows (fun i => w i.castSucc) B old.u)
    (hv : WeightedRows (fun i => w i.castSucc) V (derivative (embedScalar n a) old.u))
    (hm : ‖a*(k (Fin.last n) : ℂ)‖ ≤ M)
    (hDM : ∀ S : Mask (n+1), ‖backwardSymbol z (k (Fin.last n)+S.momentum k)‖ ≤ D)
    (hEP : ∀ S : Mask (n+1), ‖forwardSymbol z (k (Fin.last n)+S.momentum k)‖ ≤ E)
    (S : Mask n) (j : ℤ) :
    ‖(S.snoc true).coefficient (new.u.coeff j)‖ ≤
      markedStepBudget (n+1) B V * D * E * M^S.weight *
        S.productWeight (fun i => w i.castSucc) := by
  let d := n+1
  let u := scalarMap (liftLabel n) old.u
  let h := 1+derivative (embedScalar d a) u
  let l := k (Fin.last n)
  let g := AddMonoidAlgebra.single l 1 * jetExp (expCoefficients (embedScalar d) (a*(l : ℂ))) d u
  obtain ⟨U, AI, cI, hAI, hcI, heq⟩ := old.adjoin_marked hrot ha k hk
  let v := markedSolution AI cI
    (fun j : ℤ => embedScalar d ((((z^j : ℂˣ) : ℂ)-1)⁻¹))
    (fun j : ℤ => embedScalar d ((1-((z^(-j) : ℂˣ) : ℂ))⁻¹)) h g
  have he : U.u = u + label d (Fin.last n) • v := heq
  have hnew : new.u = U.u := new.unique hrot U
  have hu : HasMomentum k u := (old.hasMomentum hrot).lift
  have hub : body d u=0 := (body_liftLabel n old.u).trans old.body_zero
  have hb : body d h=1 := by
    dsimp only [h]
    rw [map_add,map_one,scalarMap_derivative,hub,map_zero,add_zero]
  have hhs : HasMomentum k h := (hasMomentum_one k).add (hu.derivative a)
  have hgs : HasOffset k l g := markedWave_offset (hu.exp_embed _ _) l
  have hMf : 0 ≤ M := zero_le_one.trans hM
  have hMw (i : Fin d) : 0 ≤ M*w i := mul_nonneg hMf (hw i)
  have hwi (i : Fin d) : w i ≤ M*w i := by nlinarith [hw i]
  have hUb : WeightedRows w B u := hf.lift hB hw
  have hVb : WeightedRows w V (derivative (embedScalar d a) u) := by
    have he := scalarMap_derivative (liftLabel n) (embedScalar n a) old.u
    rw [embedScalar_liftLabel] at he
    change WeightedRows w V (derivative (embedScalar d a) (scalarMap (liftLabel n) old.u))
    rw [← he]
    exact hv.lift hV hw
  let H : ℝ := 1+V
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hHb : WeightedRows (fun i => M*w i) H h :=
    ((weightedRows_one w hw).add hVb).raiseWeights hH0 hw hwi
  have hGb := hUb.markedSource hu hub hw hB hM (a*(l : ℂ)) hm l d
  have hvb := markedSolution_weight z hz k l (fun i => M*w i) hMw h g AI cI
    H (exponentialBudget d d B) D E hH0 (exponentialBudget_nonneg d d hB) hD hE
    hhs hgs hb hHb hGb hAI hcI hDM hEP
  rw [hnew,he,coefficient_last_mark]
  have hlast := hvb (S.snoc false) j
  simp only [Mask.productWeight, Bool.false_eq_true, if_false,mul_one,Mask.productWeight_scale] at hlast
  exact hlast.trans_eq (by unfold markedStepBudget; ring)

end KAM.I.Coeff.Laurent
