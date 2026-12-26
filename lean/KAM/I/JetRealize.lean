import KAM.I.JetInverse
import KAM.I.JetReal

/-! Exact real forces from inverse tests. The strip radii here are fixed
because only finite jets are needed. -/
noncomputable section
namespace KAM.I.Jet
open Strip
open scoped ComplexConjugate

def delta (ω : ℝ) (u : Seq) :=
  translate ω u + translate (-ω) u - (2:ℂ) • u

def Admissible (ω : ℝ) (f u : Seq) : Prop :=
  Mem 1 f ∧ Mem 1 u ∧ RealSeq f ∧ RealSeq u ∧ f 0 = 0 ∧ u 0 = 0 ∧
    StrictMono (lift u) ∧ LiftSolution ω (value f) (lift u)

variable {ρ ω : ℝ} {u f g : Seq}

theorem eval_add (hf : Mem ρ f) (hg : Mem ρ g) (hp : 0 ≤ ρ) (x : ℝ) :
    eval (f+g) x = eval f x + eval g x := by
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
  simp only [eval,Pi.add_apply,add_mul]
  exact (hf.terms hx).of_norm.tsum_add (hg.terms hx).of_norm

theorem eval_sub (hf : Mem ρ f) (hg : Mem ρ g) (hp : 0 ≤ ρ) (x : ℝ) :
    eval (f-g) x = eval f x - eval g x := by
  have hx : |(x:ℂ).im| ≤ ρ := by simpa using hp
  simp only [eval,Pi.sub_apply,sub_mul]
  exact (hf.terms hx).of_norm.tsum_sub (hg.terms hx).of_norm

theorem delta_mem (ω : ℝ) (hu : Mem ρ u) : Mem ρ (delta ω u) :=
  (((hu.translate_bound ω).1.add (hu.translate_bound (-ω)).1).1.sub (hu.scale 2).1).1

theorem eval_delta (ω : ℝ) (hu : Mem ρ u) (hp : 0 ≤ ρ) (hr : RealSeq u) (x : ℝ) :
    eval (delta ω u) x = ((value u (x+ω)+value u (x-ω)-2*value u x : ℝ) : ℂ) := by
  have h := (hu.translate_bound ω).1
  have k := (hu.translate_bound (-ω)).1
  rw [delta,eval_sub (h.add k).1 (hu.scale _).1 hp,eval_add h k hp,
    eval_translate,eval_translate,eval_scale]
  rw [← Complex.ofReal_add,← Complex.ofReal_add,← sub_eq_add_neg]
  rw [Complex.ofReal_sub (value u (x+ω)+value u (x-ω)),Complex.ofReal_add (value u (x+ω)),Complex.ofReal_mul]
  simp only [value,hr.eval_real,Complex.ofReal_ofNat]

theorem real_inverse {u : Seq} (hu : Mem 2 u) (hs : size 2 u ≤ 1)
    (hd : Mem 2 (Coeff.diagonal mode u)) (hb : size 2 (Coeff.diagonal mode u) ≤ 1/2)
    (hr : RealSeq u) :
    ∃ v, Mem 1 v ∧ size 1 v ≤ 1 ∧ RealSeq v ∧ Function.LeftInverse (lift v) (lift u) ∧
      Function.RightInverse (lift v) (lift u) := by
  obtain ⟨hm,he⟩ := hu.scale (-1)
  obtain ⟨hm',he'⟩ := hd.scale (-1)
  have hneg : Coeff.diagonal mode ((-1:ℂ) • u) = (-1:ℂ) • Coeff.diagonal mode u := by
    funext i
    simp [Coeff.diagonal_apply]
  have hr' : RealSeq ((-1:ℂ) • u) := by
    intro i
    simp [hr i]
  have h₂ : (1:ℝ)+1 = 2 := by norm_num
  obtain ⟨v,hv,hv',hvr,hh⟩ := inverse_real (ρ := 1) (R := 1) (by norm_num)
    (by rw [h₂]; exact hm) (by rw [h₂,hneg]; exact hm')
    (by rw [h₂,he,norm_neg,norm_one,one_mul]; exact hs)
    (by rw [h₂,hneg,he',norm_neg,norm_one,one_mul]; exact hb) hr'
  have hright : Function.RightInverse (lift v) (lift u) := by
    intro y
    have h := hh y
    rw [eval_scale,neg_one_mul,sub_neg_eq_add] at h
    have hvy : ((lift v y : ℝ) : ℂ) = y + eval v y := by
      rw [lift,value,Complex.ofReal_add,hvr.eval_real]
    rw [← hvy] at h
    have ht := congrArg Complex.re h
    simp only [Complex.add_re,Complex.ofReal_re] at ht
    exact ht
  exact ⟨v,hv,hv',hvr,fun x => (hu.lift_strict (by norm_num) hd hb).injective
    (hright (lift u x)),hright⟩

theorem realize (ω : ℝ) (hu : Mem 2 u) (hs : size 2 u ≤ 1)
    (hd : Mem 2 (Coeff.diagonal mode u)) (hb : size 2 (Coeff.diagonal mode u) ≤ 1/2)
    (hr : RealSeq u) (hz : u 0 = 0) :
    ∃ v, Mem 1 v ∧ size 1 v ≤ 1 ∧ RealSeq v ∧ Function.RightInverse (lift v) (lift u) ∧
      Admissible ω (compose (delta ω u) v) u := by
  obtain ⟨v,hv,hv',hvr,hleft,hright⟩ := real_inverse hu hs hd hb hr
  let f := compose (delta ω u) v
  have hm : Mem (1+(1:ℝ)) (delta ω u) := by norm_num; exact delta_mem ω hu
  have hf : Mem 1 f := (compose_on_ball zero_le_one hm hv hv').1
  have he (x : ℝ) : eval f x = eval (delta ω u) (lift v x) := by
    unfold f
    rw [eval_compose hv (hm.restrict (add_le_add_right hv' 1)).1 (by simp),
      lift,Complex.ofReal_add,value,hvr.eval_real]
  have hrf : RealSeq f := by
    apply hf.real_of_eval zero_le_one
    intro x
    rw [he,eval_delta ω hu (by norm_num) hr,Complex.ofReal_re]
  have heq (x : ℝ) : value f (lift u x) = value u (x+ω)+value u (x-ω)-2*value u x := by
    rw [value,he,hleft x,eval_delta ω hu (by norm_num) hr,Complex.ofReal_re]
  exact ⟨v,hv,hv',hvr,hright,hf,(hu.restrict (by norm_num : (1:ℝ) ≤ 2)).1,hrf,hr,
    hu.force_zero (by norm_num) hd hf zero_le_one hrf heq,hz,
    hu.lift_strict (by norm_num) hd hb,hu.lift_solution (by norm_num) hr hz heq⟩

end KAM.I.Jet
