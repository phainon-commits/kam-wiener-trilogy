import KAM.I.NewtonHolReciprocal
import KAM.I.NewtonCosts

/-! Holomorphic solution of the flux equation on complex lines of parameters. -/
noncomputable section
namespace KAM.I.Newton
open Strip

variable {S : Set ℂ} {r s M N ω J : ℝ} {u b F : ℂ → Strip.Seq}

theorem norm_by_derivative {f : Strip.Seq} (hd : Mem r (D f)) (hn : f 0 = 0) :
    size r f ≤ size r (D f) := by
  have h (i : ℤ) : mass r f i ≤ 1 * mass r (D f) i := by
    by_cases hi : i = 0
    · simp [hi,hn,D,Coeff.diagonal_apply,mass]
    have hi' : (1:ℝ) ≤ |(i:ℝ)| := by
      exact_mod_cast (show 1 ≤ |i| from Int.add_one_le_of_lt (abs_pos.mpr hi))
    have h₁ : 1 ≤ ‖mode i‖ := by
      rw [norm_mode]
      exact one_le_mul_of_one_le_of_one_le (by linarith [Real.two_le_pi]) hi'
    rw [one_mul,mass,mass,D,Coeff.diagonal_apply,norm_mul]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (norm_nonneg _) h₁) (weight_pos _ _).le
  simpa using (hd.bound h).2

theorem Hol.minus (hf : Hol S F) (hu : Hol S u) : Hol S (fun z => F z - u z) :=
  fun k => (hf k).sub (hu k)

theorem Hol.plus (hf : Hol S F) (hu : Hol S u) : Hol S (fun z => F z + u z) :=
  fun k => (hf k).add (hu k)

theorem Hol.solved_plus (h : Hol S u) (ω : ℝ) : Hol S (fun z => solvePlus ω (u z)) :=
  fun k => (differentiableOn_const (if k = 0 then 0 else (symbol ω k)⁻¹)).mul (h k)

theorem Hol.solved_minus (h : Hol S u) (ω : ℝ) : Hol S (fun z => solveMinus ω (u z)) :=
  fun k => (h.solved_plus (-ω) k).neg

theorem Hol.adjust (hb : Hol S b) (hu : Hol S u) (ho : IsOpen S)
    (hr : 0 < r) (h₁ : Bound S r 2 b) (h₂ : Bound S r M u)
    (hn : ∀ z ∈ S, 1/2 ≤ ‖b z 0‖) : Hol S (fun z => adjusted (b z) (u z)) := by
  have hp := hb.convolve hu ho hr h₁ h₂
  have hd : ∀ z ∈ S, b z 0 ≠ 0 := fun z hz => norm_pos_iff.mp (by linarith [hn z hz])
  exact hp.plus (hb.scale ((hp 0).neg.div (hb 0) hd))

theorem Bound.diff (h : Bound S r M u) (ω : ℝ) :
    Bound S r (4*M) (fun z => secondDiff ω (u z)) := by
  intro z hz
  obtain ⟨hm,hs⟩ := h z hz
  have h₁ := (hm.translate_bound ω).1.sub hm
  have h₂ := (hm.translate_bound (-ω)).1.sub hm
  have hh := h₁.1.add h₂.1
  exact ⟨hh.1,hh.2.trans (by linarith [h₁.2,h₂.2,(hm.translate_bound ω).2,
    (hm.translate_bound (-ω)).2])⟩

theorem hol_source (ho : IsOpen S) (hr : 0 < r) (hu : Hol S u) (hf : Hol S F)
    (h₁ : Bound S r (1/16) u) (h₂ : Bound S r (1/16) (fun z => D (u z)))
    (h₃ : Bound S (r+1) M F) (ω : ℝ) : Hol S (fun z => source ω (F z) (u z)) := by
  have ht := ((hu.translated ω).minus hu).plus ((hu.translated (-ω)).minus hu)
  have hc := hf.composed hu ho hr h₃ h₁ (by norm_num) (by linarith)
  have he : Hol S (fun z => residual ω (F z) (u z)) := ht.minus hc
  have hb : Bound S r (4*(1/16)+M) (fun z => residual ω (F z) (u z)) := by
    intro z hz
    obtain ⟨hm,hs⟩ := h₁ z hz
    obtain ⟨hd,hd'⟩ := h₁.diff ω z hz
    obtain ⟨hF,hF'⟩ := h₃ z hz
    obtain ⟨hg,hg'⟩ := compose_on_ball hr.le hF hm (hs.trans (by norm_num))
    have h := hd.sub hg
    exact ⟨h.1,h.2.trans (add_le_add hd' (hg'.trans hF'))⟩
  exact fun k => (hu.slopes.convolve he ho hr (slope_bound h₂) hb k).neg

theorem select_on {α : Type*} [Inhabited α] {P : ℂ → α → Prop}
    (h : ∀ z ∈ S, ∃ x, P z x) : ∃ f : ℂ → α, ∀ z ∈ S, P z (f z) := by
  classical
  exact ⟨fun z => if hz : z ∈ S then (h z hz).choose else default,
    fun z hz => by dsimp only; rw [dif_pos hz]; exact (h z hz).choose_spec⟩

theorem hol_wave {e : ℂ → ℝ} {τ γ : ℝ} {w : ℂ → Strip.Seq}
    (ho : IsOpen S) (hr : 0 < r) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hg : 0 < γ) (hd : dioph ω τ γ) (hu : Hol S u) (hf : Hol S F)
    (hF : ∀ z ∈ S, Force (F z)) (h₃ : Bound S (r+s+1) M F)
    (ha : ∀ z ∈ S, Approx ω (r+s) (e z) (F z) (u z))
    (hi : ∀ z ∈ S, FluxData ω r (F z) (u z) (w z))
    (hc : SingleCost ω s J) (hJ : 0 ≤ J) (hw : r+s ≤ 1) (he : ∀ z ∈ S, e z ≤ N) :
    Hol S w := by
  classical
  obtain ⟨b,hb⟩ := select_on
    (show ∀ z ∈ S, ∃ b, Mem r b ∧ size r b ≤ 2 ∧ conv (jacobi ω (u z)) b = unit ∧
      1/2 ≤ ‖b 0‖ ∧ w z = correctionWave ω (F z) (u z) b from hi)
  have hm : Bound S (r+s) (1/16) (fun z => D (u z)) :=
    fun z hz => ⟨(ha z hz).deriv,(ha z hz).small⟩
  have hx : Bound S (r+s) (1/16) u := fun z hz =>
    ⟨(ha z hz).mem,(norm_by_derivative (ha z hz).deriv
      (ha z hz).normalized).trans (ha z hz).small⟩
  have h₁ : Bound S r 2 b := fun z hz => ⟨(hb z hz).1,(hb z hz).2.1⟩
  have h₂ := hol_jacobi_inverse ho hr hu (hm.narrow (by linarith)) h₁ (fun z hz => (hb z hz).2.2.1)
  have hp := add_pos hr hs
  have ht := (hol_source ho hp hu hf hx hm h₃ ω).solved_minus ω
  have hm' : Bound S r (J*(2*N)) (fun z => solveMinus ω (source ω (F z) (u z))) := by
    intro z hz
    have h := ha z hz
    have hj := mem_source hp.le h.mem h.deriv (hF z hz) ω
    have hsize := (hc (by linarith) hw hj (h.source_bound (hF z hz))).2
    have hmem := (hj.solve_minus hs hτ hg hd).1
    rw [add_sub_cancel_right] at hsize hmem
    exact ⟨hmem,hsize.trans (mul_le_mul_of_nonneg_left (by linarith [he z hz]) hJ)⟩
  have ha' := (h₂.adjust ht ho hr h₁ hm' (fun z hz => (hb z hz).2.2.2.1)).solved_plus ω
  exact fun k => (ha' k).congr (fun z hz => congrFun (hb z hz).2.2.2.2 k)

end KAM.I.Newton
