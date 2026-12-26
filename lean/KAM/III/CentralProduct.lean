import KAM.III.CentralLow

/-! An arbitrary Wiener perturbation is paid against the largest full residue
mass, even when the output rows are restricted afterwards. -/
noncomputable section
namespace KAM.III
open KAM.I KAM.I.Strip KAM.II KAM.II.Transfer

variable {P L : ℕ} {B : ℝ} {f g u v : Strip.Seq}

theorem sum_central_product (hf : Mem 0 f) (hg : Mem 0 g) (hb : ResidueBound P g B) (L : ℕ) :
    centralMass P L (conv f g) ≤ size 0 f * B := by
  have hh := (weighted_conv (weight_pos 0) (weight_add le_rfl) hf.summable hg.summable).1
  have ht (s : Finset ℤ) :
      HasSum (fun j => ∑ i ∈ s, ‖f j * g (i-j)‖) (∑ i ∈ s, ∑' j, ‖f j * g (i-j)‖) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hh a).hasSum.add ih
  have hper (j : ℤ) : ∑ i ∈ central P L, ‖g (i-j)‖ ≤ B := by
    let e : ℤ ↪ ℤ := ⟨fun i => i-j,fun a b h => by change a-j = b-j at h; omega⟩
    have h := residue_part hg hb ((central P L).map e) (-j)
    rw [Finset.sum_map] at h
    apply le_trans _ h
    apply Finset.sum_le_sum
    intro i hi
    have he : i-j ≡ -j [ZMOD (P:ℤ)] := by
      rw [Int.modEq_iff_dvd,show -j-(i-j) = -i by ring]
      exact dvd_neg.mpr (central_mem.mp hi).2
    rw [if_pos (show e i % (P:ℤ) = -j % (P:ℤ) from he)]
    exact le_rfl
  have hsum : HasSum (fun j => ‖f j‖ * B) (size 0 f * B) := by
    simpa only [size,mass,weight_real,one_mul] using hf.summable.hasSum.mul_right B
  unfold centralMass
  refine (Finset.sum_le_sum (fun i _ => norm_tsum_le_tsum_norm (hh i))).trans ?_
  have he := ht (central P L)
  rw [← he.tsum_eq,← hsum.tsum_eq]
  refine he.summable.tsum_le_tsum ?_ hsum.summable
  intro j
  simp only [norm_mul,← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (hper j) (norm_nonneg _)

theorem central_add (P L : ℕ) (f g : Strip.Seq) :
    centralMass P L (f+g) ≤ centralMass P L f + centralMass P L g := by
  unfold centralMass
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => norm_add_le _ _

theorem carrier_product_diff (hu : Mem 0 u) (hv : Mem 0 v) (L : ℕ) :
    carrier (L:ℤ) u = carrier (L:ℤ) v +
      conv (expSeq (mode L • (u-v))-expSeq 0) (carrier (L:ℤ) v) := by
  have hw := ((hu.sub hv).1.scale (mode L)).1
  have hc := mem_carrier hv le_rfl (L:ℤ)
  have he := ((hw.exp_bound le_rfl).1.sub ((mem_zero 0).exp_bound le_rfl).1).1
  exact (mem_carrier hu le_rfl (L:ℤ)).eval_ext (hc.add (he.product hc le_rfl).1).1 le_rfl le_rfl
    (by
      intro x
      have hx : |(x:ℂ).im| ≤ 0 := by simp
      rw [hc.eval_add (he.product hc le_rfl).1 hx,he.eval_conv hc hx,
        (hw.exp_bound le_rfl).1.eval_sub ((mem_zero 0).exp_bound le_rfl).1 hx,
        hw.eval_exp hx,(mem_zero 0).eval_exp hx,show eval 0 (x:ℂ) = 0 by simp [eval],Complex.exp_zero,
        eval_scale,hu.eval_sub hv hx,eval_carrier hu _ hx,eval_carrier hv _ hx]
      unfold wave Newton.lift
      rw [sub_mul,one_mul,add_sub_cancel,← Complex.exp_add]
      congr 1
      ring)

theorem central_perturb (hu : Mem 0 u) (hv : Mem 0 v) (L : ℕ)
    (hb : ResidueBound P (carrier (L:ℤ) v) B) (e : ℝ)
    (he : 2*Real.pi*(L:ℝ)*size 0 (u-v) ≤ e) :
    centralMass P L (carrier (L:ℤ) u) ≤
      centralMass P L (carrier (L:ℤ) v) + Real.exp e * e * B := by
  have hc := mem_carrier hv le_rfl (L:ℤ)
  obtain ⟨hw,ht⟩ := (hu.sub hv).1.scale (mode L)
  rw [norm_mode,Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _)] at ht
  have he' := ht.le.trans he
  have hb' := residue_positive hc hb
  have h₀ := (size_zero 0).le.trans ((size_nonneg _ _).trans he')
  have hh := exp_diff hw (mem_zero 0) le_rfl he' h₀
  rw [sub_zero] at hh
  rw [carrier_product_diff hu hv L]
  refine (central_add ..).trans (add_le_add_right ?_ _)
  have hf := ((hw.exp_bound le_rfl).1.sub ((mem_zero 0).exp_bound le_rfl).1).1
  exact (sum_central_product hf hc hb L).trans
    (mul_le_mul_of_nonneg_right (hh.trans
      (mul_le_mul_of_nonneg_left he' (Real.exp_pos _).le)) hb')

end KAM.III
