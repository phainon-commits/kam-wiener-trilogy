import KAM.III.PairQuietFlux

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II KAM.I.Strip KAM.III.Relative KAM.III.Slow KAM.III.High
open Wiener (X proj)

theorem weight_tail {f : X} {K : ℕ} (hf : ∀ i : ℤ, i.natAbs ≤ K → f.val i=0) :
    Mem 0 (Jet.unpack r f) ∧ size 0 (Jet.unpack r f) ≤ ((K:ℝ)+1)^(-r)*‖f‖ := by
  let B := ((K:ℝ)+1)^(-r)
  have hB : 0 ≤ B := by positivity
  have hi (i : ℤ) : mass 0 (Jet.unpack r f) i ≤ B*‖f.val i‖ := by
    rw [mass,Strip.weight_real,one_mul]
    by_cases he : i.natAbs ≤ K
    · change ‖Wiener.coeff (Wiener.weight r) f.val i‖ ≤ _
      rw [Wiener.coeff,hf i he,zero_div,norm_zero,mul_zero]
    have hh : ((K:ℝ)+1) ≤ |(i:ℝ)| := by
      rw [← abs_cast]
      exact_mod_cast (Nat.lt_of_not_ge he : K < i.natAbs)
    have hW : ((K:ℝ)+1)^r ≤ Wiener.weight r i := Real.rpow_le_rpow (by positivity)
      (hh.trans (le_max_right _ _)) (by norm_num [r])
    have hA : 1 ≤ B*Wiener.weight r i := by
      unfold B
      rw [Real.rpow_neg (by positivity),inv_mul_eq_div,one_le_div (by positivity)]
      exact hW
    calc
      _ ≤ (B*Wiener.weight r i)*‖Jet.unpack r f i‖ :=
        le_mul_of_one_le_left (norm_nonneg _) hA
      _ = _ := by
        rw [mul_assoc]
        congr 1
        exact Wiener.mul_norm_coeff (Wiener.weight_pos r) f.val i
  have hs := (Wiener.summable f.val).mul_left B
  have ht := hs.of_nonneg_of_le (mass_nonneg _ _) hi
  exact ⟨ht,(ht.tsum_le_tsum hi hs).trans_eq (by rw [tsum_mul_left,← Wiener.norm_eq f.val]; rfl)⟩

theorem high_force_eval (f : X) {K N : ℕ} (hKN : K ≤ N) (x : ℝ) :
    |Shell.realForce (Jet.unpack r (proj N f-proj K f)) x| ≤
      2*((K:ℝ)+1)^(-r)*‖f‖ := by
  have h0 (i : ℤ) (hi : i.natAbs ≤ K) : (proj N f-proj K f).val i=0 := by
    change (proj N f).val i-(proj K f).val i=0
    rw [Wiener.proj_apply,Wiener.proj_apply,if_pos hi,if_pos (hi.trans hKN),sub_self]
  obtain ⟨hm,hn⟩ := weight_tail h0
  have hn' : ‖proj N f-proj K f‖ ≤ 2*‖f‖ :=
    (norm_sub_le _ _).trans ((add_le_add (Wiener.proj_norm N f) (Wiener.proj_norm K f)).trans_eq (by ring))
  exact ((Complex.abs_re_le_norm _).trans ((hm.eval_bound (by simp)).trans hn)).trans
    ((mul_le_mul_of_nonneg_left hn' (by positivity)).trans_eq (by ring))

theorem good_real_chart {ω C : ℝ} {hw : Irrational ω} {f : X} {K N : ℕ} {ξ : Strip.Seq}
    (reg : Shell.Regime ω 2 1 C r) (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hk : 0 < K) (hKN : K ≤ N) (hx : Good ω f K N ξ) :
    Shell.realLift (prefixLift ω f N) =
      Shell.realLift (prefixLift ω f K) ∘ Flux.vertex (fun x : ℝ => (eval ξ x).re) := by
  have hu := prefix_solution reg hw hf hk
  funext x
  have he := hx.eqn.eval (z := (x:ℂ))
    (show |(x:ℂ).im| ≤ Slow.width N by simpa using (Relative.width_pos (hk.trans_le hKN)).le)
    (hu.mem.restrict (Relative.width_spare hk hKN)).1 hx.mem hx.bound
  have hξ := hx.real.eval_real x
  change (x:ℂ)+eval (prefixLift ω f N) x =
    (x:ℂ)+eval ξ x+eval (prefixLift ω f K) ((x:ℂ)+eval ξ x) at he
  rw [← hξ,← Complex.ofReal_add] at he
  simpa only [Shell.realLift,Function.comp_apply,Flux.vertex,Complex.add_re,Complex.ofReal_re] using
    congrArg Complex.re he

theorem unpack_mem_axis (f : X) : Mem 0 (Jet.unpack r f) := by
  apply (weight_tail (K := 0) (f := f) ?_).1
  intro i hi
  have he : i=0 := by omega
  rw [he]
  exact f.property.1

theorem good_energy {ω C : ℝ} {hw : Irrational ω} {f : X} {K N : ℕ} {ξ : Strip.Seq}
    (reg : Shell.Regime ω 2 1 C r) (hf : ‖f‖ ≤ Shell.small 2 C r)
    (hk : 0 < K) (hKN : K ≤ N) (hx : Good ω f K N ξ)
    {B E₀ : ℝ} (hB : size 0 (D (D (prefixLift ω f K))) ≤ B)
    (hBM : Mem 0 (D (D (prefixLift ω f K))))
    (hE : size (Slow.width N) ξ ≤ E₀) (hsmall : 4*B*E₀ ≤ 1/4) :
    (∫ x in (0:ℝ)..1, Flux.edge ω (fun z : ℝ => (eval ξ z).re) x^2) ≤
      16*E₀*((K:ℝ)+1)^(-r)*‖f‖ := by
  let v : ℝ → ℝ := fun x => (eval ξ x).re
  let u := prefixLift ω f K
  let Hs := Shell.realLift u
  let A : ℝ → ℝ := fun x => 1+(eval (D u) x).re
  let F := Shell.realForce (Jet.unpack r (proj K f))
  let G := Shell.realForce (Jet.unpack r (proj N f-proj K f))
  let S : ℝ → ℝ := fun x => A (Flux.vertex v x)*G (Hs (Flux.vertex v x))
  let R := Flux.remainder ω v Hs A
  let Z := Flux.flux ω v A
  have hkN := hk.trans_le hKN
  have hu := on_axis (prefix_solution reg hw hf hk) (by positivity)
  have hv := on_axis (prefix_solution reg hw hf hkN) (by positivity)
  have hξ := (hx.mem.restrict (Relative.width_pos hkN).le).1
  have hcξ : Continuous v := Complex.continuous_re.comp (hξ.continuous_eval le_rfl)
  have hcA : Continuous A := continuous_const.add
    (Complex.continuous_re.comp (hu.deriv.continuous_eval le_rfl))
  have hvp : Function.Periodic v 1 := fun x => by
    unfold v
    rw [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
  have hAp : Function.Periodic A 1 := fun x => by
    unfold A
    rw [Complex.ofReal_add,Complex.ofReal_one,eval_periodic]
  have hGp : Continuous G := Complex.continuous_re.comp
    ((unpack_mem_axis (proj N f-proj K f)).continuous_eval le_rfl)
  have hsol := Shell.axis_solution hu (prefix_real ω f K)
  have hsol' := Shell.axis_solution hv (prefix_real ω f N)
  have hchart := good_real_chart (hw := hw) reg hf hk hKN hx
  have hFG : Shell.realForce (Jet.unpack r (proj N f)) = fun x => F x+G x := by
    funext x
    have hsum : proj K f+(proj N f-proj K f)=proj N f := by abel
    have he : Jet.unpack r (proj N f) = Jet.unpack r (proj K f)+Jet.unpack r (proj N f-proj K f) := by
      rw [← map_add,hsum]
    unfold Shell.realForce F G
    rw [he,(unpack_mem_axis _).eval_add (unpack_mem_axis _) (by simp),Complex.add_re]
    rfl
  rw [hFG,hchart] at hsol'
  have hder : ∀ x, HasDerivAt Hs (A x) x := Shell.axis_lift_deriv hu
  have hAder (x : ℝ) : HasDerivAt A ((eval (D (D u)) x).re) x :=
    (Complex.reCLM.hasFDerivAt.comp_hasDerivAt x (Shell.deriv_at_axis hu.deriv hBM x)).const_add 1
  have hA_bnd (x : ℝ) : 3/4 ≤ A x ∧ |A x| ≤ 2 := by
    have hh := (Complex.abs_re_le_norm _).trans ((hu.deriv.eval_bound (z := x) (by simp)).trans hu.small)
    obtain ⟨ha,hb⟩ := abs_le.mp hh
    unfold A u
    refine ⟨by linarith,?_⟩
    rw [abs_le]
    constructor <;> linarith
  have hB_bnd (x : ℝ) : |(eval (D (D u)) x).re| ≤ B :=
    (Complex.abs_re_le_norm _).trans ((hBM.eval_bound (by simp)).trans hB)
  have hcH : Continuous Hs := hsol.cont
  have hcZ : Continuous Z := by unfold Z Flux.flux Flux.conductance Flux.edge Flux.vertex; fun_prop
  have hcS : Continuous S := by unfold S Flux.vertex; fun_prop
  have hcR : Continuous R := by unfold R Flux.remainder Flux.taylorError Flux.edge Flux.vertex; fun_prop
  have hpZ : Function.Periodic Z 1 := by
    intro x
    have hV (x : ℝ) : Flux.vertex v (x+1)=Flux.vertex v x+1 := by
      unfold Flux.vertex
      rw [hvp x]; ring
    unfold Z Flux.flux Flux.conductance Flux.edge
    rw [show x+1+ω=x+ω+1 by ring,hV,hV,hAp,hAp,hvp,hvp]
  have hX (x : ℝ) : |v x| ≤ E₀ :=
    (Complex.abs_re_le_norm _).trans ((hx.mem.eval_bound (by simpa using (Relative.width_pos hkN).le)).trans hE)
  have hS (x : ℝ) : |S x| ≤ 4*((K:ℝ)+1)^(-r)*‖f‖ := by
    unfold S
    rw [abs_mul]
    exact (mul_le_mul (hA_bnd _).2 (high_force_eval f hKN _) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hco (x : ℝ) : (1/2:ℝ)*Flux.edge ω v x^2 ≤ Flux.edge ω v x*Z x := by
    have hh := mul_le_mul (hA_bnd (Flux.vertex v x)).1 (hA_bnd (Flux.vertex v (x+ω))).1
      (by norm_num : (0:ℝ)≤3/4) ((by norm_num : (0:ℝ)≤3/4).trans (hA_bnd _).1)
    unfold Z Flux.flux Flux.conductance
    exact (mul_le_mul_of_nonneg_right ((by norm_num : (1/2:ℝ)≤(3/4)*(3/4)).trans hh)
      (sq_nonneg (Flux.edge ω v x))).trans_eq (by ring)
  have heq (x : ℝ) : Z x-Z (x-ω)=S x+R x := Flux.flux_identity hsol hsol' x
  have hR (x : ℝ) : |R x| ≤ (2*B)*(Flux.edge ω v x^2+Flux.edge ω v (x-ω)^2) :=
    Flux.remainder_bound hder hAder hB_bnd (fun x => (hA_bnd x).2) x
  have hz := Flux.energy_bound (by norm_num : (0:ℝ)<1/2) hcξ hcZ hcS hcR hvp hpZ
    hX hS hco heq hR (by
      have hBE : 0 ≤ B*E₀ := mul_nonneg ((size_nonneg _ _).trans hB) ((size_nonneg _ _).trans hE)
      linarith only [hBE,hsmall])
  exact hz.trans_eq (by ring)
theorem Realization.quiet_flux_energy {ω C : ℝ} {hw : Irrational ω}
    (h : Realization hw) (reg : Shell.Regime ω 2 1 C r)
    (hsmall : 0 < Shell.small 2 C r) :
    ∃ T : ℝ, 0 < T ∧ ∀ (j : ℕ), (blocks j).loud=false →
      let p := ((blocks j).P.curr:ℝ)
      let K := ⌊H p⌋₊
      ∀ {N : ℕ}, K ≤ N → (N:ℝ) ≤ M p → ∀ {f : X}, ‖f‖ ≤ T →
      ∃ ξ : Strip.Seq, Good ω f K N ξ ∧
        size (Slow.width N) ξ ≤ 2*(costD 0*p^2*High.gamma p ‖f‖) ∧
        (∫ x in (0:ℝ)..1, Flux.edge ω (fun z : ℝ => (eval ξ z).re) x^2) ≤
          32*costD 0*p^2*(High.gamma p ‖f‖)^2 := by
  let D₀ := costD 0
  let D₂ := constant 2
  have hD₀ : 0 < D₀ := costD_pos 0
  have hD₂ : 0 < D₂ := constant_pos 2
  let T := min (Shell.small 2 C r) (min 1 (min (1/(1024*D₀)) (1/(32*D₂*D₀))))
  refine ⟨T,by unfold T; positivity,?_⟩
  intro j hq
  dsimp only
  intro N hKN hN f hf
  let p := ((blocks j).P.curr:ℝ)
  let K := ⌊H p⌋₊
  let G := High.gamma p ‖f‖
  have hp : 1 ≤ p := Nat.one_le_cast.mpr ((blocks j).P_valid.1.trans_le (blocks j).P_valid.2)
  have hp₀ := zero_lt_one.trans_le hp
  have hH : 0 < H p := Real.rpow_pos_of_pos hp₀ _
  have hG : 0 ≤ G := mul_nonneg (norm_nonneg _) (Real.rpow_nonneg hH.le _)
  have hk : 0 < K := (natural_split hp).1
  have hK : (K:ℝ) ≤ H p := Nat.floor_le hH.le
  have hfS : ‖f‖ ≤ Shell.small 2 C r := hf.trans (min_le_left _ _)
  have hf₁ : ‖f‖ ≤ 1 := hf.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hf₂ : ‖f‖ ≤ 1/(1024*D₀) :=
    hf.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hf₃ : ‖f‖ ≤ 1/(32*D₂*D₀) :=
    hf.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hs : 2*costD 0*‖f‖ ≤ 1/512 := by
    have hh := (le_div_iff₀ (by positivity : 0 < 1024*D₀)).1 hf₂
    change 2*D₀*‖f‖ ≤ _
    linarith only [hh]
  obtain ⟨ξ,hξ,hξb⟩ := h.good_prefix reg j hfS hs (K := K) rfl hKN hN
  refine ⟨ξ,hξ,hξb,?_⟩
  have hbudget : budget ((2:ℕ):ℝ) 0.0484 := by simpa only [Nat.cast_ofNat] using budget_two
  obtain ⟨hM,hM'⟩ := h.quiet_moment j hq reg hfS hK (m := 2) hbudget (Or.inr (by norm_num))
  obtain ⟨hM₀,hM₁⟩ := hM.restrict (Relative.width_pos hk).le
  let B := D₂*p^(0.0484:ℝ)*‖f‖
  let E₀ := 2*(D₀*p^2*G)
  have hpow : p^(0.0484:ℝ)*p^2*(H p)^(-r) ≤ 1 := by
    unfold H
    rw [← Real.rpow_two,← Real.rpow_mul hp₀.le,← Real.rpow_add hp₀,← Real.rpow_add hp₀]
    exact Real.rpow_le_one_of_one_le_of_nonpos hp (by norm_num [r])
  have hsmall' : 4*B*E₀ ≤ 1/4 := by
    have hf₃' := (le_div_iff₀ (by positivity : 0 < 32*D₂*D₀)).mp hf₃
    have hs' : ‖f‖^2 ≤ ‖f‖ := by simpa only [pow_two] using mul_le_of_le_one_right (norm_nonneg f) hf₁
    calc
      _ = 8*D₂*D₀*‖f‖^2*(p^(0.0484:ℝ)*p^2*(H p)^(-r)) := by unfold B E₀ G High.gamma; ring
      _ ≤ 8*D₂*D₀*‖f‖^2 := mul_le_of_le_one_right (by positivity) hpow
      _ ≤ 8*D₂*D₀*‖f‖ := mul_le_mul_of_nonneg_left hs' (by positivity)
      _ ≤ _ := by linarith only [hf₃']
  have htail : ((K:ℝ)+1)^(-r)*‖f‖ ≤ G := by
    have hh : H p ≤ (K:ℝ)+1 := (Nat.lt_floor_add_one _).le
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hH hh
      (by norm_num [r] : -r ≤ 0)) (norm_nonneg f)).trans_eq (by unfold G High.gamma; ring)
  have hen := good_energy (hw := hw) reg hfS hk hKN hξ (hM₁.trans hM') hM₀ hξb hsmall'
  calc
    _ ≤ 16*E₀*((K:ℝ)+1)^(-r)*‖f‖ := hen
    _ ≤ 16*E₀*G := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left htail (by unfold E₀; positivity)
    _ = _ := by unfold E₀; ring
end KAM.III.History
