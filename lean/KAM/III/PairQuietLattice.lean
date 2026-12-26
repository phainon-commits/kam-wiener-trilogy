import KAM.III.PairQuietCells
import KAM.III.LatticeOff
import KAM.I.WaveLinear

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

theorem eval_finset_sum {ι : Type*} {ρ : ℝ} {z : ℂ} (hz : |z.im| ≤ ρ)
    (s : Finset ι) (f : ι → Seq) (hf : ∀ j ∈ s, Mem ρ (f j)) :
    Mem ρ (∑ j ∈ s, f j) ∧ eval (∑ j ∈ s, f j) z=∑ j ∈ s, eval (f j) z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp [mem_zero],by simp [eval]⟩
  | @insert j t hj ih =>
    obtain ⟨ht,hV⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hJ := hf j (Finset.mem_insert_self _ _)
    simp only [Finset.sum_insert hj]
    exact ⟨(hJ.add ht).1,by rw [hJ.eval_add ht hz,hV]⟩

theorem lattice_average_eval {U : ℕ} (hU : 0 < U) {ρ : ℝ} {f : Seq} (hf : Mem ρ f)
    (z : ℂ) (hz : |z.im| ≤ ρ) :
    eval (Lattice.keep U f) z = (U:ℂ)⁻¹*∑ j ∈ Finset.range U, eval f (z+((j:ℝ)/U:ℝ)) := by
  have hUC : (U:ℂ) ≠ 0 := by exact_mod_cast hU.ne'
  have he : Lattice.keep U f = (U:ℂ)⁻¹ • ∑ j ∈ Finset.range U, translate ((j:ℝ)/U) f := by
    funext i
    rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    simp only [translate,← Finset.sum_mul,sum_wave_grid hU]
    by_cases hi : (U:ℤ) ∣ i
    · simp [Lattice.keep,Lattice.multiples,hi,Set.indicator,← mul_assoc,inv_mul_cancel₀ hUC]
    · simp [Lattice.keep,Lattice.multiples,hi,Set.indicator]
  rw [he,eval_scale]
  have hSum := (eval_finset_sum hz (Finset.range U)
    (fun j : ℕ => translate ((j:ℝ)/U) f) (fun j _ => (hf.translate_bound ((j:ℝ)/U)).1)).2
  rw [hSum]
  simp only [eval_translate]

theorem lattice_average_real {U : ℕ} (hU : 0 < U) {ρ : ℝ} {f : Seq} (hf : Mem ρ f)
    (x : ℝ) (hρ : 0 ≤ ρ) : eval (Lattice.keep U f) x = gridAverage U (fun x : ℝ => eval f x) x := by
  rw [lattice_average_eval hU hf x (by simpa using hρ)]
  unfold gridAverage
  simp only [Complex.ofReal_add]

theorem lattice_average_sup {U : ℕ} (hU : 0 < U) {ρ B : ℝ} {f : Seq} (hf : Mem ρ f)
    (hb : ∀ x : ℝ, ‖eval f x‖ ≤ B) (x : ℝ) (hρ : 0 ≤ ρ) :
    ‖eval (Lattice.keep U f) x‖ ≤ B := by
  rw [lattice_average_real hU hf x hρ]
  exact gridAverage_bound hU hb x

theorem lattice_eval_periodic {U : ℕ} (hU : 0 < U) {ρ : ℝ} {f : Seq}
    (hf : Mem ρ f) (hρ : 0 ≤ ρ) :
    Function.Periodic (fun x : ℝ => eval (Lattice.keep U f) x) (1/U) := by
  have hp : Function.Periodic (fun x : ℝ => eval f x) 1 := by
    intro x
    change eval f (↑(x+1:ℝ):ℂ) = eval f (x:ℂ)
    rw [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
  intro x
  change eval (Lattice.keep U f) (↑(x+1/(U:ℝ)):ℂ) = eval (Lattice.keep U f) (x:ℂ)
  rw [lattice_average_real hU hf _ hρ,lattice_average_real hU hf _ hρ]
  exact gridAverage_periodic hU hp x

theorem lattice_current_split {U : ℕ} {ω ρ : ℝ} (hw : Irrational ω) (hρ : 0 ≤ ρ)
    {C b ξ : Seq} (hC : Mem ρ C) (hb : Mem ρ b) (hξ : Mem ρ ξ) (hCb : conv C b=unit) :
    let Z := conv C (Flow.edge ω ξ)
    Lattice.drop U ξ = Lattice.inverseOff U ω (conv b (Lattice.drop U Z)) +
      Lattice.inverseOff U ω (conv b (Lattice.keep U Z)) := by
  let Z := conv C (Flow.edge ω ξ)
  have he := (Flow.edge_mem ω hξ).1
  have hz := (hC.product he hρ).1
  have hd : Mem ρ (Lattice.drop U Z) := (Flow.restrict_set hz (Lattice.off U)).1
  have hk : Mem ρ (Lattice.keep U Z) := (Flow.restrict_set hz (Lattice.multiples U)).1
  have hSplit : conv b (Lattice.drop U Z)+conv b (Lattice.keep U Z) = Flow.edge ω ξ := by
    rw [← hb.conv_add hd hk hρ,
      add_comm,Lattice.split]
    unfold Z
    have hbc := conv_comm C b
    rw [← conv_assoc (weight_pos _) (weight_add hρ) hb.summable hC.summable he.summable,
      ← hbc,hCb,unit,unit_conv]
  change Lattice.drop U ξ = Lattice.inverseOff U ω (conv b (Lattice.drop U Z)) +
    Lattice.inverseOff U ω (conv b (Lattice.keep U Z))
  rw [← Lattice.inverse_add, hSplit,Lattice.inv_edge hw]

end KAM.III.History
