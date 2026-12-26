import KAM.III.PairLoudDifference

noncomputable section
namespace KAM.III.History.Loud
open Finset UnitAddTorus

variable {d : ℕ}

def toTorus (x : Fin d → ℝ) : UnitAddTorus (Fin d) := fun i => (x i : AddCircle (1:ℝ))

theorem toTorus_surj : Function.Surjective (@toTorus d) := by
  intro x
  have hx (i : Fin d) : ∃ y : ℝ, (y : AddCircle (1:ℝ))=x i :=
    QuotientAddGroup.mk_surjective (x i)
  choose y hy using hx
  exact ⟨y,funext hy⟩

theorem toTorus_add (x y : Fin d → ℝ) : toTorus (x+y)=toTorus x+toTorus y := by
  ext i
  exact AddCircle.coe_add (p:=(1:ℝ)) (x i) (y i)

theorem torus_diffList_eq {F : UnitAddTorus (Fin d) → ℂ} (v : List (Fin d → ℝ))
    (x : Fin d → ℝ) :
    diffList (v.map toTorus) F (toTorus x)=differences v (F ∘ toTorus) x := by
  induction v generalizing x with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons,diffList,torusDifference,differences,← toTorus_add,ih]

def realSteps (n : Fin d → ℤ) (a : List (Fin d)) : List (Fin d → ℝ) :=
  (a.filter fun i => n i ≠ 0).flatMap (fun i => List.replicate 8 (Pi.single i ((1/2:ℝ)/(n i:ℝ))))

theorem realSteps_map (n : Fin d → ℤ) (a : List (Fin d)) :
    (realSteps n a).map toTorus=coordinateSteps 8 n a := by
  simp only [realSteps,coordinateSteps,List.map_flatMap,List.map_replicate]
  apply congrArg ((a.filter fun i => n i ≠ 0).flatMap)
  funext i
  congr 1
  ext j
  by_cases h : j=i
  · subst j
    simp [toTorus]
  · simp [toTorus,Pi.single_eq_of_ne h]

theorem realSteps_length (n : Fin d → ℤ) (a : List (Fin d)) :
    (realSteps n a).length ≤ 8*a.length := by
  induction a with
  | nil => simp [realSteps]
  | cons i a ih =>
    by_cases h : n i=0
    · simpa [realSteps,h] using ih.trans (Nat.mul_le_mul_left 8 (Nat.le_succ a.length))
    · simpa [realSteps,h, Nat.mul_succ,add_comm 8] using Nat.add_le_add_left ih 8

theorem realSteps_product (n : Fin d → ℤ) (a : List (Fin d)) :
    ((realSteps n a).map norm).prod ≤ (a.map fun i => (majorant (n i)^8)⁻¹).prod := by
  induction a with
  | nil => simp [realSteps]
  | cons i a ih =>
    by_cases h : n i=0
    · simpa [realSteps,h,majorant] using ih
    · have hcast : (n i:ℝ) ≠ 0 := by exact_mod_cast h
      have hm : (1:ℝ) ≤ |(n i:ℝ)| := by
        have hh : (1:ℤ) ≤ |n i| := Int.add_one_le_of_lt (abs_pos.mpr h)
        exact_mod_cast hh
      have hterm : ‖(Pi.single i ((1/2:ℝ)/(n i:ℝ)) : Fin d → ℝ)‖^8 ≤ (majorant (n i)^8)⁻¹ := by
        rw [Pi.norm_single,Real.norm_eq_abs,abs_div,show |(1/2:ℝ)|=1/2 by norm_num,majorant,max_eq_right hm]
        simp only [div_eq_mul_inv]
        rw [← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (by nlinarith only [inv_nonneg.mpr (abs_nonneg (n i:ℝ))]) 8
      have hc := mul_le_mul hterm ih (List.prod_nonneg (fun x hx => by obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx; exact norm_nonneg y))
        (by positivity : 0 ≤ (majorant (n i)^8)⁻¹)
      simpa only [realSteps,List.filter_cons,decide_not,h,decide_false,Bool.not_false,if_true,
        List.flatMap_cons,List.map_append,List.prod_append,List.map_replicate,List.prod_replicate,
        List.map_cons,List.prod_cons] using hc

end KAM.III.History.Loud
