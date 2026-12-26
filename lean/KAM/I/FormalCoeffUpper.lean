import KAM.I.FormalTaggedExtends
import KAM.I.Diophantine

open scoped BigOperators
namespace KAM.I.Coeff.Laurent

theorem coefficient_extension_upper_of_diagonal {ω r s : ℝ} {n : ℕ}
    (hω : Irrational ω) (hs : 0 ≤ s)
    (hK : BddAbove (Set.range (Strip.K ω (r-s-(n : ℝ)+1))))
    (hdiag : ∀ (F : Finset ℤ) (f : Modes ℂ) (j : ℤ),
      (taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n (fun _ => f)).coeff j =
        (n.factorial : ℂ) * Jet.formal ω F f.coeff n n j) :
    ∃ F : ContinuousMultilinearMap ℝ (fun _ : Fin n => Wiener.X) Wiener.X,
      Jet.Extends ω r s n (fun x => F (fun _ => x)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (x : Wiener.X),
        ‖F (fun _ => x)-F (fun _ => Wiener.proj N x)‖ ≤
          C*Strip.phi ω (r-s-(n : ℝ)+1) (N+1)*‖x‖^n ∧
        ‖F (fun _ => x)-Wiener.proj N (F (fun _ => x))‖ ≤
          C*Strip.phi ω (r-s-(n : ℝ)+1) (N+1)*‖x‖^n := by
  let τ := (r-s-(n : ℝ)+1)/2
  have hτr : 2*τ = r-s-(n : ℝ)+1 := by dsimp [τ]; ring
  have hK' : BddAbove (Set.range (Strip.K ω (2*τ))) := hτr ▸ hK
  let γ := Strip.gamma ω τ
  have hγ : 0 < γ := Strip.gamma_pos_of_bdd hω hK'
  have hd : Strip.dioph ω τ γ := Strip.dioph_gamma ω τ
  have hτ : 0 ≤ τ := zero_le_one.trans (hd.exponent hγ)
  have hr : labelExponent τ n+s=r := by unfold labelExponent; rw [hτr]; ring
  let F := realKernelForm (n := n) hτ hs hγ hd
  have hEx : Jet.Extends ω (labelExponent τ n+s) s n (fun x => F (fun _ => x)) :=
    realKernelForm_extends_of_diagonal hτ hs hγ hd hdiag
  rw [hr] at hEx
  refine ⟨F,hEx,?_⟩
  obtain ⟨C,hC,h⟩ := realKernelForm_cutoff_bounds hτ hs hγ hd n
  refine ⟨C,hC,?_⟩
  intro N x
  simpa only [F,hτr,Finset.prod_const,Finset.card_univ,Fintype.card_fin] using h N (fun _ => x)

theorem coefficient_extension_uniform_norm_of_diagonal {τ s : ℝ} {n : ℕ}
    (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {ω γ : ℝ} (_hγ : 0 < γ) (_hd : Strip.dioph ω τ γ),
      (∀ (F : Finset ℤ) (f : Modes ℂ) (j : ℤ),
        (taggedResponse (rotationUnit ω) (2*↑Real.pi*Complex.I) F n (fun _ => f)).coeff j =
          (n.factorial : ℂ) * Jet.formal ω F f.coeff n n j) →
      ∃ F : ContinuousMultilinearMap ℝ (fun _ : Fin n => Wiener.X) Wiener.X,
        Jet.Extends ω (labelExponent τ n+s) s n (fun x => F (fun _ => x)) ∧
          ‖F‖ ≤ C*(γ⁻¹)^(2*n) := by
  obtain ⟨C,hC,h⟩ := realKernelForm_bound (n := n) hτ hs
  exact ⟨C,hC,fun hγ hd ht =>
    ⟨realKernelForm hτ hs hγ hd,realKernelForm_extends_of_diagonal hτ hs hγ hd ht,h hγ hd⟩⟩

end KAM.I.Coeff.Laurent
