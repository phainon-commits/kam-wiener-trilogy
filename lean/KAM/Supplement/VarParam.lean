import KAM.Supplement.VarBounds
import KAM.Supplement.VarBase
import KAM.III.PairQuietLattice

noncomputable section
namespace KAM.Supplement

open KAM.I.Strip KAM.III.Profile
open scoped ComplexConjugate

def varPair (q : ℕ) (a : ℂ) : Seq :=
  spike (q:ℤ) a + spike (-(q:ℤ)) (conj a)

theorem varPair_real (q : ℕ) (a : ℂ) : RealSeq (varPair q a) := by
  intro j
  have h₁ : (-j = (q:ℤ)) ↔ j = -(q:ℤ) := by omega
  have h₂ : (-j = -(q:ℤ)) ↔ j = (q:ℤ) := by omega
  simp only [varPair, Pi.add_apply, spike, h₁, h₂, map_add]
  split_ifs <;> simp [add_comm]

theorem varPair_mem (q : ℕ) (a : ℂ) : Mem 0 (varPair q a) :=
  (Mem.add (summable_spike _ _ _) (summable_spike _ _ _)).1

theorem varPair_eval (q : ℕ) (a : ℂ) (x : ℝ) :
    eval (varPair q a) x = a * wave (q:ℤ) x + conj a * wave (-(q:ℤ)) x := by
  have h₁ : Mem 0 (spike (q:ℤ) a) := summable_spike _ _ _
  have h₂ : Mem 0 (spike (-(q:ℤ)) (conj a)) := summable_spike _ _ _
  rw [varPair,h₁.eval_add h₂ (z:=x) (by simp),eval_spike,eval_spike]

structure VarFreq (s : ℕ) where
  q : Fin s → ℕ
  pos : ∀ i, 0 < q i
  inj : Function.Injective q

def varArray {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) : Phase where
  seq := ∑ i, varPair (f.q i) (a i)
  weighted := by
    classical
    let S := Finset.univ.image (fun i => (f.q i:ℤ)) ∪
      Finset.univ.image (fun i => -(f.q i:ℤ))
    apply summable_of_ne_finset_zero (s := S)
    intro j hj
    have hz (i : Fin s) : varPair (f.q i) (a i) j = 0 := by
      have h₁ : j ≠ (f.q i:ℤ) := fun he => hj (he ▸ Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      have h₂ : j ≠ -(f.q i:ℤ) := fun he => hj (he ▸ Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
      simp [varPair,spike,h₁,h₂]
    rw [Finset.sum_apply, Finset.sum_eq_zero (fun i _ => hz i), norm_zero, mul_zero]
  real := by
    intro j
    rw [Finset.sum_apply,Finset.sum_apply,map_sum]
    exact Finset.sum_congr rfl (fun i _ => varPair_real (f.q i) (a i) j)
  mean_zero := by
    rw [Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have h₁ : (0:ℤ) ≠ (f.q i:ℤ) := by have := f.pos i; omega
    have h₂ : (0:ℤ) ≠ -(f.q i:ℤ) := by omega
    simp [varPair,spike,h₁,h₂]

theorem varArray_at {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) (i : Fin s) :
    (varArray f a).seq (f.q i) = a i := by
  classical
  change (∑ l, varPair (f.q l) (a l)) (f.q i:ℤ) = a i
  rw [Finset.sum_apply,Finset.sum_eq_single i]
  · have hn : (f.q i:ℤ) ≠ -(f.q i:ℤ) := by have := f.pos i; omega
    simp [varPair,spike,hn]
  · intro l _ hl
    have h₁ : (f.q i:ℤ) ≠ (f.q l:ℤ) := by
      intro h
      apply hl
      apply f.inj
      exact_mod_cast h.symm
    have h₂ : (f.q i:ℤ) ≠ -(f.q l:ℤ) := by have := f.pos i; omega
    simp [varPair,spike,h₁,h₂]
  · simp

theorem varArray_zero {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) {j : ℕ}
    (hj : ∀ i, j ≠ f.q i) : (varArray f a).seq j = 0 := by
  change (∑ i, varPair (f.q i) (a i)) (j:ℤ) = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  have h₁ : (j:ℤ) ≠ (f.q i:ℤ) := by
    exact_mod_cast hj i
  have h₂ : (j:ℤ) ≠ -(f.q i:ℤ) := by have := f.pos i; omega
  simp [varPair,spike,h₁,h₂]

theorem varArray_sparse {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) :
    sparse s (varArray f a) := by
  classical
  refine ⟨Finset.univ.image f.q, Finset.card_image_le.trans (by simp), ?_⟩
  intro j _ hj
  by_contra h
  apply hj
  exact varArray_zero f a (fun i he => h (he ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)))

theorem varArray_degree {s d : ℕ} (f : VarFreq s) (a : Fin s → ℂ)
    (h : ∀ i, a i ≠ 0 → f.q i ≤ d) : degree d (varArray f a) := by
  intro j hj
  change (∑ i, varPair (f.q i) (a i)) j = 0
  rw [Finset.sum_apply]
  apply Finset.sum_eq_zero
  intro i _
  by_cases ha : a i = 0
  · simp [ha,varPair,spike]
  · have hq := h i ha
    have h₁ : j ≠ (f.q i:ℤ) := by
      intro he
      apply (not_le_of_gt hj)
      simpa [he] using hq
    have h₂ : j ≠ -(f.q i:ℤ) := by
      intro he
      apply (not_le_of_gt hj)
      simpa [he] using hq
    simp [varPair,spike,h₁,h₂]

theorem varArray_eval {s : ℕ} (f : VarFreq s) (a : Fin s → ℂ) (x : ℝ) :
    eval (varArray f a).seq x =
      ∑ i, (a i * wave (f.q i:ℤ) x + conj (a i) * wave (-(f.q i:ℤ)) x) := by
  change eval (∑ i, varPair (f.q i) (a i)) x = _
  rw [(KAM.III.History.eval_finset_sum (ρ:=0) (z:=x) (by simp) Finset.univ
    (fun i => varPair (f.q i) (a i)) (fun i _ => varPair_mem _ _)).2]
  simp_rw [varPair_eval]

theorem varPhase_ext {p q : Phase} (h : p.seq = q.seq) : p = q := by
  cases p
  cases q
  cases h
  rfl

theorem varArray_exists {s : ℕ} {p : Phase} (hp : sparse s p) :
    ∃ (f : VarFreq s) (a : Fin s → ℂ), p = varArray f a := by
  classical
  obtain ⟨S,hS,hmem⟩ := hp
  let S₀ := S.filter (fun n => 0<n)
  let U := S₀ ∪ Finset.Icc 1 s
  have hcard₀ : S₀.card ≤ s := (Finset.card_filter_le _ _).trans hS
  have hcard₁ : s ≤ U.card := by
    have hu : Finset.Icc 1 s ⊆ U := Finset.subset_union_right
    have h := Finset.card_le_card hu
    rw [Nat.card_Icc] at h
    omega
  obtain ⟨T,hleft,hright,hT⟩ :=
    Finset.exists_subsuperset_card_eq (s:=S₀) (t:=U) Finset.subset_union_left hcard₀ hcard₁
  let e : Fin s ≃ T := (Finset.equivFinOfCardEq hT).symm
  let f : VarFreq s :=
    ⟨fun i => (e i).val, fun i => by
      have hi : (e i).val ∈ U := hright (e i).property
      rcases Finset.mem_union.mp hi with hi|hi
      · exact (Finset.mem_filter.mp hi).2
      · exact (Finset.mem_Icc.mp hi).1,
      fun _ _ h => e.injective (Subtype.ext h)⟩
  let a := fun i => p.seq (f.q i:ℤ)
  have hpos (j : ℕ) : p.seq (j:ℤ) = (varArray f a).seq (j:ℤ) := by
    by_cases h : j ∈ T
    · obtain ⟨i,hi⟩ := e.surjective ⟨j,h⟩
      have hi' : f.q i = j := congrArg Subtype.val hi
      rw [← hi',varArray_at]
    · rw [varArray_zero f a (j:=j) (fun i hi => h (hi.symm ▸ (e i).property))]
      by_cases h0 : j = 0
      · simpa only [h0,Int.natCast_zero] using p.mean_zero
      · by_contra h'
        apply h
        apply hleft
        exact Finset.mem_filter.mpr ⟨hmem j (Nat.pos_of_ne_zero h0) h',Nat.pos_of_ne_zero h0⟩
  have he : p.seq = (varArray f a).seq := by
    funext j
    rcases le_total 0 j with hj|hj
    · rw [← abs_of_nonneg hj,Int.abs_eq_natAbs]
      exact hpos _
    · have hh := hpos j.natAbs
      rw [← Int.abs_eq_natAbs,abs_of_nonpos hj,p.real,(varArray f a).real] at hh
      have hh' := congrArg (starRingEnd ℂ) hh
      simpa only [starRingEnd_self_apply] using hh'
  exact ⟨f,a,varPhase_ext he⟩

end KAM.Supplement
