import KAM.III.PairHistoryScales
import KAM.III.PairQuietSavings

/-! Exact power margins for the physical force of the loud lift construction. -/
noncomputable section
namespace KAM.III.History.Loud

def l₀ : ℝ := 2*alpha-3
def a : ℝ := (l₀+mu)/2
def χ : ℝ := 0.018-a
def lengthPower : ℝ := 3+l₀
def e : ℝ := 1-mu
def p : ℝ := dExponent/2
def target : ℝ := -0.008
def edge : ℝ := -5.018

structure Row where
  height : ℝ
  freq : ℝ
  shift : ℝ

def Row.second (b : Row) : ℝ := b.height-2*b.shift
def Row.cost (b : Row) : ℝ := b.second+r*b.freq
def Row.first (b : Row) : ℝ := b.height+b.freq-b.shift
def Row.regrade (b : Row) (v J : ℝ) : ℝ := b.second+b.freq+v+r*J

def fB : Row := ⟨-a-e-p,p,dExponent⟩
def pureHeight : Row := ⟨2*dExponent-lengthPower,p,dExponent⟩
def fD : Row := ⟨-a-2*dExponent,dExponent,e⟩
def mixedHeight : Row := ⟨dExponent+p-lengthPower,dExponent,dExponent⟩
def cubic : Row := ⟨-2*a-3*dExponent,dExponent,dExponent⟩
def outerMask : Row := ⟨-lengthPower,dExponent,dExponent⟩
def innerMask : Row := ⟨2*mu-lengthPower,1,e⟩

def correction (b : Row) : ℝ := -2+b.freq+b.height-0.018-1+b.shift

theorem parameter_margins :
    0 < χ ∧ χ < dExponent ∧ dExponent < e ∧
    0 < (l₀-mu)/2-χ ∧ dExponent-1-mu-χ < 0 ∧
    2-3*dExponent-l₀-mu < 0 ∧
    2+l₀-3*a-3*dExponent < -0.0058 ∧
    0 < lengthPower-0.018-2 ∧ 0 < lengthPower-0.018-1 := by
  norm_num [χ,a,l₀,lengthPower,e,mu,dExponent,alpha]

theorem slow_costs :
    fB.cost < target ∧ pureHeight.cost < target ∧ fD.cost < target ∧
    mixedHeight.cost < target ∧ cubic.cost < target ∧ outerMask.cost < target ∧
    fB.regrade fD.height dExponent < -0.360 ∧
    pureHeight.regrade fD.height dExponent < -0.360 := by
  norm_num [Row.cost,Row.second,Row.regrade,fB,pureHeight,fD,mixedHeight,cubic,outerMask,
    a,e,p,lengthPower,l₀,mu,dExponent,r,target,alpha]

theorem inner_costs :
    innerMask.second < edge ∧ innerMask.cost < target ∧
    correction fB + max (-3*fB.shift) (max (-fB.shift-2) (fB.freq-3.018)) < -5.356 ∧
    correction fD + max (-3*fD.shift) (max (-fD.shift-2) (fD.freq-3.018)) < -5.054 := by
  norm_num [innerMask,Row.second,Row.cost,correction,fB,fD,a,e,p,lengthPower,l₀,mu,dExponent,r,
    target,edge,alpha,max_def]

theorem two_cancellations :
    -(0.678:ℝ)-4.693 < edge ∧ -(1.6758:ℝ)-3.69 < edge ∧
    -(2.019:ℝ)-3.018 < edge ∧ -(6.036:ℝ) < edge := by norm_num [edge]

theorem size_of_lift :
    fB.height+1 < 0 ∧ pureHeight.height+1 < 0 ∧ fD.height+1 < 0 ∧
    mixedHeight.height+1 < 0 ∧ cubic.height+1 < 0 ∧ outerMask.height+1 < 0 ∧
    correction fB+1 < 0 ∧ correction fD+1 < 0 ∧ innerMask.height+1 < 0 := by
  norm_num [correction,fB,pureHeight,fD,mixedHeight,cubic,outerMask,innerMask,
    a,e,p,lengthPower,l₀,mu,dExponent,alpha]

theorem two_cubic_centers :
    lengthPower-2*a+(dExponent-1-mu-χ)+max (mu-2-dExponent) (-a-2*dExponent-2) ≤ -mu-χ ∧
    lengthPower-2*a+(dExponent-2-χ)+max (-1-dExponent) (χ-1-2*dExponent) ≤ -mu-χ := by
  norm_num [lengthPower,l₀,a,χ,dExponent,mu,alpha,max_def]

/-- With unchanged signs, the force bound for the fast profile reaches the radius scale.
One missing inverse divisor would miss that scale by an entire power of the slow denominator. -/
theorem critical_fast :
    edge+r=target ∧ target < edge+r+e ∧
    (lengthPower-0.018+1)/2-2 = 2*delta := by
  norm_num [edge,target,r,e,lengthPower,l₀,alpha,mu,delta]

end KAM.III.History.Loud
