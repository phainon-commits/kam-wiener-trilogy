import KAM.I.FitBest

/-! Best polynomial approximation with the actual projected Taylor polynomial. -/
namespace KAM.I.Shell
open Wiener (X proj indices)
open Fit Grid Envelope
open Jet (unpack formal)
variable {ω τ γ r s : ℝ}

theorem section_formula {m : ℕ} {P : ℕ → X → X} (h : Section m ω r s P)
    (N : ℕ) (x : X) :
    unpack s (P (N+1) x) = ∑ j ∈ Finset.range m,
      formal ω (indices (size N)) (unpack r (proj (size N) x)) (j+1) (j+1) := by
  obtain ⟨a,ha,hf⟩ := h.rows (N+1) x
  have he := ha 1
  simp only [row,one_smul,one_pow] at he
  rw [he,map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hf j (Finset.mem_range.mp hj),show Fit.band (N+1) = size N by simp [Fit.band]]
  rfl

theorem thm_best (hw : Irrational ω) (hs : 0 ≤ s)
    (hd : Strip.dioph ω τ γ) (hg : 0 < γ) (hr : 2*τ+1 ≤ r)
    (hk : BddAbove (Set.range (Strip.K ω (r-s)))) (m : ℕ) (hm : 0 < m) :
    ∃ ε R S c : ℝ, 0 < ε ∧ 0 < R ∧ 0 < S ∧ 0 < c ∧
      ∀ t, 0 < t → t ≤ R → ∃ N : ℕ, ∃ P : X → X,
        t * size N ≤ c ∧ c < t * size (N+1) ∧ DegreeLE m P ∧
        (∀ x, unpack s (P x) = ∑ j ∈ Finset.range m,
          formal ω (indices (size N)) (unpack r (proj (size N) x)) (j+1) (j+1)) ∧
        ε*(t*M m (Strip.K ω (r-s)) t) ≤ bestError m (actual ω r s) t ∧
        bestError m (actual ω r s) t ≤ ballError (actual ω r s) P t ∧
        ballError (actual ω r s) P t ≤ S*(t*M m (Strip.K ω (r-s)) t) := by
  obtain ⟨C,h⟩ := available hd hg hr
  obtain ⟨ε,R,_,he,hR,_,hl⟩ := h.actual_best hw hs hk m hm
  obtain ⟨c,S,P,hc,hS,hsec,hP⟩ := h.actual_witness hw hs hk m
  refine ⟨ε,min R c,S,c,he,by positivity,hS,hc,?_⟩
  intro t ht ht'
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ht'
  obtain ⟨N,hN,hN',hdeg,hfit⟩ := hP t ht h₂
  refine ⟨N,P (N+1),hN,hN',hdeg,section_formula hsec N,(hl t ht h₁).1,?_,
    ballError_le ht.le hfit⟩
  unfold bestError
  refine csInf_le ?_ ⟨_,hdeg,rfl⟩
  refine ⟨0,?_⟩
  rintro _ ⟨Q,hQ,rfl⟩
  exact (norm_nonneg _).trans (le_csSup (error_bdd (fit_bdd hdeg hfit) hQ)
    ⟨0,(norm_zero : ‖(0:X)‖ = 0).le.trans ht.le,rfl⟩)

end KAM.I.Shell
