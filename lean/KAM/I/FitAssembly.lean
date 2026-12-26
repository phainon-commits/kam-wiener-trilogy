import KAM.I.FitMultiple
import KAM.I.GridSelection

/-! The whole-ball estimates under local shell and analytic test bounds. -/
namespace KAM.I.Fit
open Wiener (L1 X)
open Strip (K K_pos K_weight)
open Grid Envelope
variable {m n : ℕ} {ω A c C u v b B r : ℝ} {F : X → X} {P : ℕ → X → X} {a : X}

structure Tests (m : ℕ) (ω A u v b B r : ℝ) (F : X → X) (a : X) : Prop where
  unit : ‖a‖ ≤ 1
  positive : 0 < u ∧ 0 < v ∧ 0 < b ∧ 0 < B
  ray : ∃ f : ℂ → L1, ∃ w R : ℝ, 0 < w ∧ 0 < R ∧
    DiffContOnCl ℂ f (Metric.ball 0 1) ∧ (∀ z : ℂ, ‖z‖ = 1 → ‖f z‖ ≤ R) ∧
    (∀ x : ℝ, 0 ≤ x → w*x ≤ 1/2 → f (↑(w*x)) = (F (x • a)).val) ∧
    diskCoeff f (m+1) ≠ 0
  mixed : ∀ t, 0 < t → t ≤ r → ∀ q : ℕ, 2*m < q →
    M m (K ω A) t/2 < K ω A q * cut t q^m → PhysicalTest m q ω A t u v b B F a

theorem best_assembly (hω : Irrational ω) (hb : BddAbove (Set.range (K ω A)))
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) (hr : 0 < r)
    (s : ∀ t, 0 < t → t ≤ r → ShellData m ω A t c C F P)
    (d : Tests m ω A u v b B r F a) :
    ∃ ε R S : ℝ, 0 < ε ∧ 0 < R ∧ 0 < S ∧ ∀ t, 0 < t → t ≤ R →
      ε*(t*M m (K ω A) t) ≤ bestError m F t ∧ bestError m F t ≤ S*(t*M m (K ω A) t) := by
  obtain ⟨u',v',b',B'⟩ := d.positive
  obtain ⟨f,w,L,hw,hL,hd,hf,ht,hl⟩ := d.ray
  obtain ⟨ray⟩ := ray_from_disk hw hL hd hf ht hl
  obtain ⟨V,hV⟩ := hb
  obtain ⟨ε,R,hε,hR,h⟩ := minimax (K := K ω A) (B := V)
    (fun q hq => ⟨K_pos hω A hq,hV (Set.mem_range_self q)⟩) d.unit ray u' v'
    (show 0 < 2*B by positivity) b'
  refine ⟨ε,min (min R c) r,2*C/c^m,hε,by positivity,by positivity,?_⟩
  intro t hp ht'
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (t ≤ R ∧ t ≤ c) ∧ t ≤ r by simpa only [le_min_iff] using ht')
  obtain ⟨N,_,_,hP,hfit⟩ := fit_ball ⟨V,hV⟩ hp h2 hc' hC.le (s t hp h3)
  have htest := physical_large hω ⟨V,hV⟩ hp u' v' B' (d.mixed t hp h3)
  rw [← weight_eq_M m (K_weight ω A) (fun _ hq => K_pos hω A hq) ⟨V,hV⟩ hp] at hfit ⊢
  exact (h t hp h1 htest _ (2*C/c^m) (by positivity) hP hfit).1

/-- Coefficient estimates are local to finite cutoffs and do not involve the
nonlinear response or its error. -/
structure TailData (n : ℕ) (ω A l L : ℝ) (T : X → X) (P : ℕ → X → X) : Prop where
  degree : DegreeLE (n+1) T
  parts : ∀ N, ∃ d : X → ℕ → X,
    (∀ f z, T (z • f) - P (N+1) (z • f) = row (n+1+1) (d f) z) ∧
    (∀ f, d f 0 = 0) ∧
    (∀ f, ‖f‖ ≤ 1 → ∀ j, j ≤ n → ‖d f (j+1)‖ ≤ L*beyond j (K ω A) (size N)) ∧
    (∀ q : ℕ, size N < q → ∃ f, ‖f‖ ≤ 1 ∧ l*H n (K ω A) q ≤ ‖d f (n+1)‖)

theorem radius_assembly {T : X → X} {l L : ℝ}
    (hω : Irrational ω) (hb : BddAbove (Set.range (H n (K ω A))))
    (hc : 0 < c) (hc' : c ≤ 1) (hC : 0 < C) (hr : 0 < r) (hl : 0 < l) (hL : 0 < L)
    (s : ∀ t, 0 < t → t ≤ r → ShellData (n+1) ω A t c C F P)
    (d : Tests (n+1) ω A u v b B r F a) (p : TailData n ω A l L T P) :
    ∃ ε R S : ℝ, 0 < ε ∧ 0 < R ∧ 0 < S ∧ ∀ t, 0 < t → t ≤ R →
      ε*(t^(n+1)*D n (K ω A) t) ≤ ballError F T t ∧
      ballError F T t ≤ S*(t^(n+1)*D n (K ω A) t) := by
  obtain ⟨u',v',b',B'⟩ := d.positive
  obtain ⟨f,w,U,hw,hU,hd,hf,ht,hf'⟩ := d.ray
  obtain ⟨ray⟩ := ray_from_disk hw hU hd hf ht hf'
  obtain ⟨k,hk,hk'⟩ := fixed_multiple hc
  let V := ((k:ℝ)^(-A)/(k:ℝ)^2)⁻¹
  have hV : 0 < V := by unfold V; positivity
  have hw' := K_weight ω A
  obtain ⟨_,R,ε,S,_,hR,hε,hS,h⟩ := radius_estimates hw' (fun _ hq => K_pos hω A hq)
    hb d.unit ray u' v' (show 0 < 2*B by positivity) b' hV hl hL
    (show 0 < 2*C/c^(n+1) by positivity)
  refine ⟨ε,min (min R c) r,S,hε,by positivity,hS,?_⟩
  intro t hp ht'
  obtain ⟨⟨h1,h2⟩,h3⟩ := (show (t ≤ R ∧ t ≤ c) ∧ t ≤ r by simpa only [le_min_iff] using ht')
  obtain ⟨N,hN,hN',hP,hfit⟩ := fit_ball (hw'.bdd hb) hp h2 hc' hC.le (s t hp h3)
  have htest := physical_large hω (hw'.bdd hb) hp u' v' B' (d.mixed t hp h3)
  obtain ⟨e,he,hz,hu,hlo⟩ := p.parts N
  have hlt (q : ℕ) (hq : 1 < t*q) : size N < q := by
    by_contra! he'
    exact hq.not_ge ((mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr he') hp.le).trans (hN.trans hc'))
  exact (h t hp h1 htest _ _ hP p.degree hfit k (size N) hk (hk' t N hN')
    (fun _ hq => K_multiple hω A hk ((size_pos N).trans hq)) e he hz hu
    (fun q hq => hlo q (hlt q hq))).2

end KAM.I.Fit
