import KAM.I.FormalTaggedFourier

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem taggedForce_diag {n : ℕ} (f : Modes ℂ) (q : ℤ) :
    taggedForce (fun _ : Fin n => f) q =
      (∑ i : Fin n, label n i)*embedScalar n (f.coeff q) := by
  rw [taggedForce,Finset.sum_mul]

theorem taggedResponse_diag {n : ℕ} (z : ℂˣ) (a : ℂ) (F : Finset ℤ) (f : Modes ℂ) (j : ℤ) :
    (taggedResponse z a F n (fun _ => f)).coeff j =
      (Mask.all n).coefficient
        (((finitePicard z a F (fun q => (∑ i : Fin n, label n i)*embedScalar n (f.coeff q)))^[n+1] 0).coeff j) := by
  have he : taggedForce (fun _ : Fin n => f) =
      fun q => (∑ i : Fin n, label n i)*embedScalar n (f.coeff q) :=
    funext (taggedForce_diag f)
  change (modeMask (Mask.all n) (taggedIterate z a F (fun _ => f) (n+1))).coeff j = _
  rw [modeMask_coeff,taggedIterate,he]

theorem realKernelForm_extends_of_diagonal {ω τ s γ : ℝ} {n : ℕ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) (hγ : 0 < γ) (hd : Strip.dioph ω τ γ)
    (hdiag : ∀ (F : Finset ℤ) (f : Modes ℂ) (j : ℤ),
      (taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n (fun _ => f)).coeff j =
        (n.factorial : ℂ) * Jet.formal ω F f.coeff n n j) :
    Jet.Extends ω (labelExponent τ n+s) s n (fun x => realKernelForm (n := n) hτ hs hγ hd (fun _ => x)) := by
  intro N x hx
  let F := Wiener.indices N
  let r := labelExponent τ n+s
  let X₀ := Jet.unpack r x
  let f := encodeForce F X₀
  let hr := rotationUnit_nonresonant hd hγ
  let G := weightedKernelSum τ s ω hr (fun _ : Fin n => x.val)
  obtain ⟨p,hp⟩ := Jet.formal_pack ω r s hs x N n
  have hf : f.coeff = X₀ := encodeForce_coeff_supported _ _ hx
  have h0 : x.val 0=0 := x.property.1
  have hsupp (j : ℤ) (hj : j ∉ F) : x.val j=0 := by
    rw [← Wiener.mul_coeff (Wiener.weight_pos r) x.val j]
    change (Wiener.weight r j : ℂ)*X₀ j=0
    have h : X₀ j=0 := hx j hj
    rw [h,mul_zero]
  let c := (n.factorial : ℝ)
  have hG : G = c • (p n).val := by
    apply lp.ext
    funext j
    change weightedKernelSum τ s ω hr (fun _ : Fin n => x.val) j = (c • (p n).val) j
    rw [weightedKernelSum_finite hr F _ (fun _ => hsupp) (fun _ => h0) j]
    change (Wiener.weight s j : ℂ) * (taggedResponse (rotationUnit ω)
      (2*↑Real.pi*Complex.I) F n (fun _ => f)).coeff j = _
    rw [hdiag,hf]
    have hP := congrFun (hp n) j
    change Wiener.coeff (Wiener.weight s) (p n).val j = Jet.formal ω F X₀ n n j at hP
    rw [← hP,lp.coeFn_smul,Pi.smul_apply,Complex.real_smul, ← mul_assoc,
      mul_comm (Wiener.weight s j : ℂ), mul_assoc, Wiener.mul_coeff (Wiener.weight_pos s)]
    simp only [c,Complex.ofReal_natCast]
  have he : realKernelForm (n := n) hτ hs hγ hd (fun _ : Fin n => x)=p n := by
    rw [realKernelForm_apply]
    change c⁻¹ • Wiener.realProj G = p n
    rw [hG,map_smul,Wiener.realProj_embed,smul_smul,inv_mul_cancel₀ (by dsimp [c]; positivity),one_smul]
  change Jet.unpack s (realKernelForm (n := n) hτ hs hγ hd (fun _ => x)) = _
  rw [he]
  exact hp n

end KAM.I.Coeff.Laurent
