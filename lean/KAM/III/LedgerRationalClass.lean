import KAM.III.LedgerRationalBands

noncomputable section
namespace KAM.III

def paperClassBounds : Fin 8 → ℝ×ℝ×ℝ :=
  ![(-0.025,-0.016,0.146),(-0.016,-0.009,0.115),(-0.009,0,0.086),(0,0.01,0.072),
    (0.01,0.02,0.060),(0.02,0.03,0.045),(0.03,0.04,0.030),(0.04,0.0485,0.016)]

def rationalLedgerPoint (w γ σ μ e : ℝ) : Ledger.Point :=
  ⟨100000*w,100000*γ,100000*σ,100000*(μ-e),100000*e⟩

theorem rational_ledger_domain (i : Fin 8) {w γ σ μ e : ℝ}
    (hw₀ : 0 ≤ w) (hw₁ : w ≤ 0.00958)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ w+0.00015)
    (hσ₀ : (paperClassBounds i).1-0.00005 ≤ σ)
    (hσ₁ : σ ≤ (paperClassBounds i).2.1+0.00005)
    (hcut : -(0.01459:ℝ)+w-2*γ ≤ σ)
    (hμ₀ : (paperClassBounds i).2.2-w-0.00020 ≤ μ-e)
    (hμ₁ : μ-e ≤ (paperClassBounds i).2.2)
    (he₀ : 0 ≤ e) (he₁ : e ≤ 0.00958) :
    Ledger.Domain (rationalLedgerPoint w γ σ μ e) := by
  have hx : Ledger.Box (100000*(paperClassBounds i).1) (100000*(paperClassBounds i).2.1)
      (100000*(paperClassBounds i).2.2) (rationalLedgerPoint w γ σ μ e) := by
    refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;>
      dsimp [rationalLedgerPoint] <;> linarith
  fin_cases i <;> norm_num [paperClassBounds] at hx
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  · exact .inr (.inr (.inr (.inl hx)))
  · exact .inr (.inr (.inr (.inr (.inl hx))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hx)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl hx))))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr hx))))))

theorem rational_ledger_phys (w γ σ μ e : ℝ) :
    let z := rationalLedgerPoint w γ σ μ e
    z.wExp=w ∧ z.gExp=γ ∧ z.sExp=σ ∧ z.mu/100000=μ ∧ z.e/100000=e := by
  simp only [rationalLedgerPoint,Ledger.Point.wExp,Ledger.Point.gExp,Ledger.Point.sExp,Ledger.Point.mu]
  exact ⟨by ring,by ring,by ring,by ring,by ring⟩

end KAM.III
