import KAM.I.ShellActual
import KAM.I.ShellClosed

/-! The uniform expansion and existence criterion. Frequencies and real
input/output norms are those of the Wiener chart. -/
noncomputable section
namespace KAM.I.Shell
open Fit Grid Envelope Filter Topology Asymptotics
open Jet (Forms Extends unpack)
open Wiener (X)

variable {ω r s : ℝ} {n : ℕ} {A : Forms}

def solves (ω r s : ℝ) (x y : X) : Prop :=
  LiftSolution ω (realForce (unpack r x)) (realLift (unpack s y))

def HasExpansion (ω r s : ℝ) (m : ℕ) : Prop :=
  (∃ δ : ℝ, 0 < δ ∧ ∀ x : X, ‖x‖ ≤ δ → ∃ y : X,
    StrictMono (realLift (unpack s y)) ∧ solves ω r s x y) ∧
  (∃ P : X → X, DegreeLE m P ∧ Jet.Peano m (solves ω r s) P)

theorem solves.unique {x y z : X} (h : solves ω r s x y) (hw : Irrational ω)
    (hm : StrictMono (realLift (unpack s y))) (g : solves ω r s x z)
    (hs : 0 ≤ s) : z = y := by
  have eq := LiftSolution.unique hw h hm g
  have mem (u : X) : Strip.Mem 0 (unpack s u) :=
    (real_cost hs (Wiener.mem_coeff (Wiener.weight_pos s) u.val)).1
  apply Jet.unpack_inj s
  apply (mem z).eval_ext (mem y) le_rfl le_rfl
  intro t
  rw [← (Jet.unpack_real s z).2.eval_real t, ← (Jet.unpack_real s y).2.eval_real t]
  exact congrArg Complex.ofReal (add_left_cancel (congrFun eq t))

theorem Response.expansion (h : Response ω r s n A)
    (hw : Irrational ω) (hs : 0 ≤ s)
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r)
    (hv : Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0)) :
    HasExpansion ω r s (n+1) := by
  obtain ⟨δ,hδ,hu⟩ := h.branch
  have hb := hv.bddAbove_range
  obtain ⟨τ,γ,C,hr⟩ := regime_of_H hw hs hb hex
  obtain ⟨B,d,hB,hd,hb'⟩ :=
    hr.actual_lipschitz_zero hw hs ((Strip.K_weight _ _).bdd hb)
  refine ⟨⟨δ,hδ,fun x hx => ⟨actual ω r s x,(hu x hx).2.2.1,
    (hu x hx).2.2.2.2.2.1⟩⟩,taylor (n+1) A,taylor_degree _ _,?_⟩
  intro ε hε
  have he := (h.peano.mpr hv).bound hε
  obtain ⟨a,ha,h₁⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp he
  refine ⟨min δ (min d a),lt_min hδ (lt_min hd ha),?_⟩
  intro f y hy hp hq
  obtain ⟨hf,hfd,hfa⟩ := (show ‖f‖ ≤ δ ∧ ‖f‖ ≤ d ∧ ‖f‖ ≤ a by
    simpa only [le_min_iff] using hq)
  have hh : solves ω r s f (actual ω r s f) := (hu f hf).2.2.2.2.2.1
  rw [hh.unique hw (hu f hf).2.2.1 hy hs]
  have hbe : ∃ U : ℝ, ∀ x, ‖x‖ ≤ ‖f‖ → ‖actual ω r s x‖ ≤ U :=
    ⟨B*‖f‖,fun x hx => (hb' x (hx.trans hfd)).trans
      (mul_le_mul_of_nonneg_left hx hB.le)⟩
  have he' : ‖remainder ω r s n A ‖f‖‖ ≤ ε*‖‖f‖^(n+1)‖ := h₁ ⟨hp,hfa⟩
  rw [Real.norm_of_nonneg (show 0 ≤ ‖f‖^(n+1) by positivity)] at he'
  refine le_trans ?_ ((le_abs_self _).trans he')
  exact le_csSup (error_bdd hbe (taylor_degree (n+1) A)) ⟨f,le_rfl,rfl⟩

theorem HasExpansion.necessary (h : HasExpansion ω r s (n+1))
    (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r) :
    Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0) := by
  obtain ⟨P,hP,hp⟩ := h.2
  have hp' : Jet.Peano (n+1) (Jet.Pair ω r s) P := by
    intro ε hε
    obtain ⟨d,hd,hf⟩ := hp ε hε
    exact ⟨d,hd,fun x y hx => hf x y hx.2.2.2.2.2.2.2⟩
  obtain ⟨h₀,A,hA,hz,he⟩ := Jet.prop_jet hw (Nat.succ_pos n) hr hs hP hp'
  have hR := actual_radius hw hr hs hex hz (fun j hj hj' => (he j hj hj').1)
  obtain ⟨a,ha,hs₀⟩ := hR.branch
  apply hR.peano.mp
  rw [isLittleO_iff]
  intro ε hε
  obtain ⟨δ,hδ,hf⟩ := hp ε hε
  filter_upwards [Ioc_mem_nhdsGT (lt_min ha hδ)] with t ht
  obtain ⟨ht,ht'⟩ := ht
  change 0 < t at ht
  have h₁ : 0 ≤ remainder ω r s n A t := by
    unfold remainder ballError
    by_cases hb : BddAbove (errors (actual ω r s) (taylor (n+1) A) t)
    · exact (norm_nonneg _).trans (le_csSup hb ⟨0,by simpa using ht.le,rfl⟩)
    rw [Real.sSup_of_not_bddAbove hb]
  rw [Real.norm_of_nonneg h₁,Real.norm_of_nonneg (show 0 ≤ t^(n+1) by positivity)]
  apply ballError_le ht.le
  intro f hfl
  rw [show taylor (n+1) A f = P f from (hA f).symm]
  rcases eq_or_ne f 0 with rfl|hf₀
  · rw [actual_zero hw,h₀,sub_self,norm_zero]
    positivity
  apply (hf f _ (hs₀ f (hfl.trans (le_min_iff.mp ht').1)).2.2.2.2.2.1
    (norm_pos_iff.mpr hf₀) (hfl.trans (le_min_iff.mp ht').2)).trans
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hfl _) hε.le

/-- For degree at least two the right-hand arithmetic condition alone
provides the small analytic existence radius. The row constructor is
the sufficiency direction of the coefficient theorem. -/
theorem expansion_iff (hw : Irrational ω) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hn : 1 ≤ n)
    (ext : ∀ j, BddAbove (Set.range (H j (Strip.K ω (r-s)))) → hasRow ω r s (j+1)) :
    HasExpansion ω r s (n+1) ↔ Tendsto (H n (Strip.K ω (r-s))) atTop (𝓝 0) := by
  have hex : n = 0 → ∃ α g, 0 < g ∧ Strip.dioph ω α g ∧ 2*α+1 ≤ r :=
    fun h => False.elim (by omega)
  refine ⟨fun h => h.necessary hw hr hs hex,?_⟩
  intro h
  obtain ⟨A,_,_,hA,_⟩ := actual_of_rows hw hr hs h.bddAbove_range hex ext
  exact hA.expansion hw hs hex h

end KAM.I.Shell
