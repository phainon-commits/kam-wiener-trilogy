import KAM.I.ShellWiener
import KAM.I.ShellHol

/-! Convergence in the actual weighted Wiener spaces. -/
noncomputable section
namespace KAM.I.Shell
open Strip Newton Filter Topology

variable {p : ℝ} {U : ℕ → Strip.Seq}

def Converges (p : ℝ) (U : ℕ → Strip.Seq) (v : Strip.Seq) : Prop :=
  Wiener.Mem (Wiener.weight p) v ∧ (∀ n, Wiener.Mem (Wiener.weight p) (U n)) ∧
    Tendsto (fun n => Wiener.size (Wiener.weight p) (U n - v)) atTop (𝓝 0)

theorem limit_wiener (hm : ∀ n, Wiener.Mem (Wiener.weight p) (U n))
    (hs : Summable (fun n => Wiener.size (Wiener.weight p) (inc U n))) :
    ∃ v, Converges p U v := by
  let X := fun n => Wiener.pack (Wiener.weight_pos p) (hm n)
  have he n : Wiener.coeff (Wiener.weight p) (X n) = U n := Wiener.coeff_pack _ _
  have hb : Summable (fun n => X (n+1) - X n) := by
    apply Summable.of_norm
    apply hs.congr
    intro n
    rw [Wiener.norm_sub (Wiener.weight_pos p),he,he]
    rfl
  let a := (∑' n, (X (n+1) - X n)) + X 0
  have ht : Tendsto X atTop (𝓝 a) := by
    apply (hb.hasSum.tendsto_sum_nat.add_const (X 0)).congr
    intro n
    rw [Finset.sum_range_sub X,sub_add_cancel]
  refine ⟨Wiener.coeff (Wiener.weight p) a,
    Wiener.mem_coeff (Wiener.weight_pos p) a,hm,?_⟩
  have hh := (ht.sub_const a).norm
  rw [sub_self,norm_zero] at hh
  apply hh.congr
  intro n
  rw [Wiener.norm_sub (Wiener.weight_pos p),he]

theorem real_cost {f : Strip.Seq} (hp : 0 ≤ p) (hm : Wiener.Mem (Wiener.weight p) f) :
    Mem 0 f ∧ size 0 f ≤ Wiener.size (Wiener.weight p) f := by
  have hh (i) : mass 0 f i ≤ Wiener.weight p i * ‖f i‖ := by
    rw [mass,weight_real,one_mul]
    exact le_mul_of_one_le_left (norm_nonneg _) (Wiener.weight_ge_one hp i)
  have ht := Summable.of_nonneg_of_le (mass_nonneg _ _) hh hm
  exact ⟨ht,ht.tsum_le_tsum hh hm⟩

theorem real_diff {f g : Strip.Seq} (hp : 0 ≤ p) (hf : Wiener.Mem (Wiener.weight p) f)
    (hg : Wiener.Mem (Wiener.weight p) g) :
    Mem 0 (f-g) ∧ size 0 (f-g) ≤ Wiener.size (Wiener.weight p) (f-g) := by
  apply real_cost hp
  have he : Wiener.coeff (Wiener.weight p)
      (Wiener.pack (Wiener.weight_pos p) hf - Wiener.pack (Wiener.weight_pos p) hg) = f-g := by
    have hh (x y : Wiener.L1) : Wiener.coeff (Wiener.weight p) (x-y) =
        Wiener.coeff (Wiener.weight p) x - Wiener.coeff (Wiener.weight p) y := by
      funext i
      simp [Wiener.coeff,sub_div]
    rw [hh,Wiener.coeff_pack,Wiener.coeff_pack]
  exact he ▸ Wiener.mem_coeff (Wiener.weight_pos p) _

theorem Converges.coeff {v : Strip.Seq} (h : Converges p U v) (hp : 0 ≤ p) (k : ℤ) :
    Tendsto (fun n => U n k) atTop (𝓝 (v k)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ h.2.2
  intro n
  have hh := real_diff hp (h.2.1 n) h.1
  simpa [mass] using (hh.1.coeff k).trans hh.2

theorem Converges.eval_real {v : Strip.Seq} (h : Converges p U v) (hp : 0 ≤ p) (x : ℝ) :
    Tendsto (fun n => eval (U n) x) atTop (𝓝 (eval v x)) := by
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply squeeze_zero (fun _ => norm_nonneg _) _ h.2.2
  intro n
  have hh := real_diff hp (h.2.1 n) h.1
  have hx : |(x:ℂ).im| ≤ 0 := by simp
  rw [← (real_cost hp (h.2.1 n)).1.eval_sub (real_cost hp h.1).1 hx]
  exact (hh.1.eval_bound hx).trans hh.2

end KAM.I.Shell
