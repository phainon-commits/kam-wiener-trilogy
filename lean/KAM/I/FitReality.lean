import KAM.I.FitExtract

/-! Reality of all coefficients follows from reality on a positive interval. -/
open Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace KAM.I.Fit
open Wiener (L1 X)
open Grid

theorem closed_wiener : IsClosed (X : Set L1) := by
  have hc (i : ℤ) : Continuous (fun a : L1 => a i) :=
    (lp.lipschitzWith_one_eval (E := fun _ : ℤ => ℂ) 1 i).continuous
  have he : (X : Set L1) = {a : L1 | a 0 = 0} ∩
      ⋂ k : ℤ, {a : L1 | a (-k) = conj (a k)} := by
    ext a
    simp only [Set.mem_inter_iff,Set.mem_iInter,Set.mem_ofPred_eq]
    rfl
  rw [he]
  exact (isClosed_eq (hc 0) continuous_const).inter
    (isClosed_iInter fun k => isClosed_eq (hc (-k)) (Complex.continuous_conj.comp (hc k)))

variable {f : ℂ → L1} {B : ℝ}

theorem disk_real (hd : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B)
    (hr : ∀ x : ℝ, 0 < x → x < 1/2 → f x ∈ X) (i : ℕ) : diskCoeff f i ∈ X := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have h := (extract_uniform (g := fun _ => f) (S := Set.univ)
      (fun _ _ => hd) (fun _ _ => hb) i).tendsto_at (Set.mem_univ 0)
    apply closed_wiener.mem_of_tendsto h
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with x hx hx'
    exact X.smul_mem _ (X.sub_mem (hr x hx hx') (X.sum_mem
      (fun j hj => X.smul_mem _ (ih j (Finset.mem_range.mp hj)))))

theorem row_val (n : ℕ) (a : ℕ → X) (x : ℝ) :
    (row n a x).val = row n (fun i => (a i).val) x := by
  change X.subtype (row n a x) = _
  rw [row,map_sum]
  simp only [row,map_smul,Submodule.subtype_apply]

theorem disk_real_series (hd : DiffContOnCl ℂ f (ball 0 1))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ B)
    (hr : ∀ x : ℝ, 0 < x → x < 1/2 → f x ∈ X) :
    ∃ a : ℕ → X, (∀ i, (a i).val = diskCoeff f i) ∧ (∀ i, ‖a i‖ ≤ B) ∧
      ∀ x : ℝ, |x| < 1 → ∀ y : X, f x = y.val →
        Tendsto (fun n => row n a x) atTop (𝓝 y) := by
  let a (i : ℕ) : X := ⟨_,disk_real hd hb hr i⟩
  refine ⟨a,fun _ => rfl,fun i => disk_bound hb i,?_⟩
  intro x hx y hy
  apply tendsto_subtype_rng.mpr
  simp only [row_val,← hy]
  exact disk_row hd hx

end KAM.I.Fit
