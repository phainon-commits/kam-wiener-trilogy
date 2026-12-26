import KAM.III.LedgerAll

/-! Consequences of the rational certificate used by the signed stage.
The exponents in this file are in ordinary units, not integer units of
10⁻⁵. -/
noncomputable section
namespace KAM.III.Ledger

namespace Point
variable (x : Point)

def wExp := x.w/100000
def gExp := x.g/100000
def sExp := x.s/100000
def loExp := x.lo/100000
def hiExp := x.hi/100000
def betaExp := x.beta/100000
def chiExp := x.chi/100000
def shiftExp := x.shift/100000
def massExp := x.m/100000
def widthExp := x.v/100000
def countExp := max 12050 x.v₁/100000
def returnExp := x.q/100000
def taylorExp := x.p/100000
def derivativeExp (ζ : ℝ) := -x.betaExp+x.taylorExp+x.massExp-ζ

theorem return_branches : x.returnExp = max (0.2654-x.widthExp) (x.widthExp+x.massExp) := by
  unfold returnExp q widthExp massExp
  rcases le_total (26540-x.v) (x.v+x.m) with h|h
  · rw [max_eq_right h, max_eq_right (by linarith : (0.2654:ℝ)-x.v/100000 ≤ x.v/100000+x.m/100000)]
    ring
  · rw [max_eq_left h, max_eq_left (by linarith : x.v/100000+x.m/100000 ≤ (0.2654:ℝ)-x.v/100000)]
    ring

theorem taylor_balance : 2.01*x.taylorExp = x.betaExp+x.returnExp := by
  unfold taylorExp betaExp returnExp p
  ring

theorem mass_balance : x.massExp = 2*x.shiftExp+0.0001 := by
  unfold massExp shiftExp m
  ring

theorem lag_balance : x.shiftExp+x.gExp = x.wExp+0.0002 := by
  unfold shiftExp gExp wExp shift
  ring

theorem count_width : x.countExp ≤ x.widthExp := by
  unfold countExp widthExp v
  exact div_le_div_of_nonneg_right (le_max_left _ _) (by norm_num)

theorem width_return : x.widthExp+x.massExp ≤ x.returnExp := by
  rw [return_branches]
  exact le_max_right _ _

theorem proxy_upper {ζ : ℝ} (hζ : 0 ≤ ζ) :
    x.hiExp+3*x.sExp-x.widthExp-ζ ≤ 0.5-4*x.shiftExp-0.00035 := by
  have hv : x.v₃ ≤ x.v := (le_max_right _ _).trans (le_max_right _ _)
  unfold v₃ at hv
  unfold hiExp sExp widthExp shiftExp
  linarith

theorem proxy_error_upper {ζ : ℝ} (hζ : 0 ≤ ζ) :
    x.hiExp+x.sExp-x.widthExp-ζ-x.betaExp ≤ -2*x.shiftExp-0.00035 := by
  have hv : x.v₂ ≤ x.v := (le_max_left _ _).trans (le_max_right _ _)
  unfold v₂ at hv
  unfold hiExp sExp widthExp betaExp shiftExp
  linarith

end Point

structure SignedBounds (x : Point) : Prop where
  positive_shift : 0.00005 ≤ x.shiftExp
  mass_hi : x.massExp ≤ 0.01966
  mass_pos : 0 < x.massExp
  density : 0.1205 ≤ x.countExp
  count_width : x.countExp ≤ x.widthExp
  return_hi : x.returnExp ≤ 0.23616
  return_density : x.widthExp+x.massExp ≤ x.returnExp
  taylor_lo : 0.27 < x.taylorExp
  taylor_hi : x.taylorExp < 0.346
  count_taylor : x.countExp < x.taylorExp
  taylor_chi : x.taylorExp < x.chiExp
  taylor_mass : x.taylorExp+x.massExp < 0.5
  cutoff_budget : 2*x.massExp+x.chiExp < 0.5-0.0073
  proxy_budget : 2*x.massExp < 4*x.shiftExp+0.00035
  collar_margin : x.mu/100000-0.36 < 2*x.sExp-x.widthExp-x.massExp-0.032
  curvature_margin : 0 < x.betaExp+2*x.sExp-x.widthExp-x.massExp
  drift_margin : ∀ ζ ≤ x.massExp,
    x.derivativeExp ζ+0.0026 < 3*x.sExp-x.widthExp-ζ
  speed_margin : ∀ ζ ≤ x.massExp,
    x.taylorExp+0.110 < x.loExp+3*x.sExp-x.widthExp-ζ
  angle_zero : x.returnExp-1.5+0.14 < -x.betaExp
  angle_one : x.returnExp-1.5+0.496 < x.taylorExp-x.betaExp

theorem signed_bounds {x : Point} (hx : Domain x) : SignedBounds x := by
  have h := all_bounds hx
  have hm : 0 ≤ x.m := by unfold Point.m; linarith [h.shift.1]
  have hvq : x.v+x.m ≤ x.q := le_max_right _ _
  have hvc : max 12050 x.v₁ ≤ x.v := le_max_left _ _
  refine ⟨?_,?_,?_,?_,x.count_width,?_,x.width_return,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · unfold Point.shiftExp; linarith [h.shift.1]
  · unfold Point.massExp Point.m; linarith [h.shift.2]
  · unfold Point.massExp Point.m; linarith [h.shift.1]
  · unfold Point.countExp
    linarith [le_max_left (12050:ℝ) x.v₁]
  · unfold Point.returnExp; linarith [h.q]
  · unfold Point.taylorExp; linarith [h.p.1]
  · unfold Point.taylorExp; linarith [h.p.2]
  · unfold Point.countExp Point.taylorExp; linarith [h.p.1,h.q]
  · unfold Point.taylorExp Point.chiExp; linarith [h.p.2,h.chi.1]
  · unfold Point.taylorExp Point.massExp Point.m; linarith [h.p.2,h.shift.2]
  · have h' := h.cutoff
    unfold Point.cutoff at h'
    unfold Point.massExp Point.m Point.chiExp
    linarith
  · rw [x.mass_balance]
    linarith
  · have h' := h.variation
    unfold Point.variation at h'
    unfold Point.sExp Point.widthExp Point.massExp
    linarith
  · have h' := h.reserve
    unfold Point.reserve at h'
    unfold Point.betaExp Point.sExp Point.widthExp Point.massExp
    linarith
  · intro ζ _
    have h' := h.drift
    unfold Point.drift at h'
    unfold Point.derivativeExp Point.betaExp Point.taylorExp Point.massExp Point.sExp Point.widthExp
    linarith
  · intro ζ hζ
    have h' := h.window
    unfold Point.window at h'
    unfold Point.taylorExp Point.loExp Point.sExp Point.widthExp Point.massExp at *
    linarith
  · unfold Point.returnExp Point.betaExp; linarith [h.q,h.beta.2]
  · unfold Point.returnExp Point.taylorExp Point.betaExp; linarith [h.q,h.p.1,h.beta.2]

end KAM.III.Ledger
