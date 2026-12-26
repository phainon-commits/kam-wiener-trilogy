import KAM.III.PairLoudJetProduct

noncomputable section
namespace KAM.III.History.Loud
open UnitAddTorus KAM.I KAM.I.Strip Filter

theorem toTorus_eq_of_periodic {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hp : ∀ x (k : Fin d → ℤ), F (x+(fun i => (k i:ℝ)))=F x)
    {x y : Fin d → ℝ} (hxy : toTorus x=toTorus y) : F x=F y := by
  have h (i : Fin d) : ∃ k : ℤ, (k:ℝ)=x i-y i := by
    have hh := congrFun hxy i
    have he : (((x i-y i):ℝ):AddCircle (1:ℝ))=0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.mpr hh
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (1:ℝ)).mp he
    exact ⟨k,by simpa only [zsmul_eq_mul,mul_one] using hk⟩
  choose k hk using h
  have he : x=y+(fun i => (k i:ℝ)) := by
    funext i
    change x i=y i+(k i:ℝ)
    linarith only [hk i]
  rw [he,hp]

theorem toTorus_openQuotient (d : ℕ) : IsOpenQuotientMap (@toTorus d) := by
  apply IsOpenQuotientMap.piMap
  intro i
  exact QuotientAddGroup.isOpenQuotientMap_mk

theorem real_profile_descend {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF : Continuous F) (hp : ∀ x (k : Fin d → ℤ), F (x+(fun i => (k i:ℝ)))=F x) :
    ∃ g : C(UnitAddTorus (Fin d),ℂ), ∀ x, g (toTorus x)=F x := by
  let lift := fun x : UnitAddTorus (Fin d) => Classical.choose (toTorus_surj x)
  let g := F ∘ lift
  have he (x : Fin d → ℝ) : g (toTorus x)=F x :=
    toTorus_eq_of_periodic hp (Classical.choose_spec (toTorus_surj (toTorus x)))
  have hg : Continuous g := by
    rw [← (toTorus_openQuotient d).continuous_comp_iff]
    simpa only [Function.comp_def,he] using hF
  exact ⟨⟨g,hg⟩,he⟩

theorem real_profile_Fourier {d : ℕ} {F : (Fin d → ℝ) → ℂ}
    (hF : Continuous F) (hp : ∀ x (k : Fin d → ℤ), F (x+(fun i => (k i:ℝ)))=F x)
    (ν : Fin d → ℤ) {B R J : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) (hR' : R ≤ 6)
    (hJ : 1 ≤ J) (hν : ∀ i, |(ν i:ℝ)| ≤ J) (hj : BoundedJets (8*d) B F) :
    ∃ a : Seq, Wiener.Mem (Wiener.weight R) a ∧
      Wiener.size (Wiener.weight R) a ≤ J^R*profileFourierConstant d R*B ∧
      ∀ x : ℝ, eval a x = F (fun i => (ν i:ℝ)*x) := by
  obtain ⟨g,hg⟩ := real_profile_descend hF hp
  have hge : (g ∘ toTorus)=F := funext hg
  obtain ⟨a,ha,hn,he⟩ := Fourier_trace_of_jets g ν hB hR hR' hJ hν (hge.symm ▸ hj)
  exact ⟨a,ha,hn,fun x => (he x).trans (hg _)⟩

end KAM.III.History.Loud
