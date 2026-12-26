import KAM.III.PairQuietLattice
import KAM.III.PairQuietDisplacement

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip

theorem lattice_transfer_identity {U : ℕ} {ω ρ : ℝ} (hw : Irrational ω) (hρ : 0 ≤ ρ)
    {C b av ξ : Seq} (hC : Mem ρ C) (hb : Mem ρ b) (ha : Mem ρ av)
    (hξ : Mem ρ ξ) (hCb : conv C b=unit) :
    let Z := conv C (Flow.edge ω ξ)
    Lattice.drop U ξ =
      Lattice.inverseOff U ω (conv b (Lattice.drop U Z)) +
      Lattice.inverseOff U ω (conv av (Lattice.keep U Z)) +
      Lattice.inverseOff U ω (conv (b-av) (Lattice.keep U Z)) := by
  let Z := conv C (Flow.edge ω ξ)
  have hz := (hC.product (Flow.edge_mem ω hξ).1 hρ).1
  have hk : Mem ρ (Lattice.keep U Z) := (Flow.restrict_set hz (Lattice.multiples U)).1
  have hs := (hb.sub ha).1
  have he : conv av (Lattice.keep U Z)+conv (b-av) (Lattice.keep U Z) =
      conv b (Lattice.keep U Z) := by
    rw [← add_conv (weight_pos _) (weight_add hρ) ha.summable hs.summable hk.summable,
      add_comm,sub_add_cancel]
  have hh := lattice_current_split (U:=U) hw hρ hC hb hξ hCb
  change Lattice.drop U ξ = _ + Lattice.inverseOff U ω (conv b (Lattice.keep U Z)) at hh
  change Lattice.drop U ξ = Lattice.inverseOff U ω (conv b (Lattice.drop U Z)) +
    Lattice.inverseOff U ω (conv av (Lattice.keep U Z)) +
    Lattice.inverseOff U ω (conv (b-av) (Lattice.keep U Z))
  rw [add_assoc,← Lattice.inverse_add,he]
  exact hh

theorem reciprocal_two_vertices {A D : ℝ → ℝ} {m C K : ℝ}
    (hA : ∀ x, HasDerivAt A (D x) x) (hD : ∀ x, |D x| ≤ K)
    (hm : 0 < m) (hb : ∀ x, m ≤ A x ∧ A x ≤ C)
    (x y z w : ℝ) :
    |(A x*A y)⁻¹-(A z*A w)⁻¹| ≤
      (C/m^4)*K*(|x-z|+|y-w|) := by
  have hpos (x : ℝ) : 0 < A x := hm.trans_le (hb x).1
  have hC : 0 ≤ C := ((hpos x).trans_le (hb x).2).le
  have hx := Flux.displacement_lipschitz hA hD z x
  have hy := Flux.displacement_lipschitz hA hD w y
  have hprod : |A x*A y-A z*A w| ≤ C*K*(|x-z|+|y-w|) := by
    rw [show A x*A y-A z*A w=(A x-A z)*A y+A z*(A y-A w) by ring]
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (hpos y),abs_of_pos (hpos z)]
    have h₁ := mul_le_mul hx (hb y).2 (hpos y).le ((abs_nonneg _).trans hx)
    have h₂ := mul_le_mul (hb z).2 hy (abs_nonneg _) hC
    linarith only [h₁,h₂]
  have hP : 0 < A x*A y := mul_pos (hpos x) (hpos y)
  have hQ : 0 < A z*A w := mul_pos (hpos z) (hpos w)
  have ht : m^4 ≤ (A x*A y)*(A z*A w) := by
    have h₁ := mul_le_mul (hb x).1 (hb y).1 hm.le (hpos x).le
    have h₂ := mul_le_mul (hb z).1 (hb w).1 hm.le (hpos z).le
    exact (by ring : m^4=(m*m)*(m*m)) ▸ mul_le_mul h₁ h₂ (by positivity) hP.le
  rw [inv_sub_inv hP.ne' hQ.ne',abs_div,abs_sub_comm,abs_of_pos (mul_pos hP hQ)]
  exact (div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) ht).trans
    ((div_le_div_of_nonneg_right hprod (by positivity)).trans_eq (by ring))

theorem transfer_real_phase {H A B : ℝ → ℝ} {K C R : ℝ}
    (hH : ∀ x, HasDerivAt H (A x) x) (hA : ∀ x, HasDerivAt A (B x) x)
    (hB : ∀ x, |B x| ≤ K) (hA' : ∀ x, |A x| ≤ C)
    {x ξ v E T : ℝ} (h : |ξ-v-(E+T)| ≤ R) :
    |H (x+ξ)-(H (x+v)+A (x+v)*T+A (x+v)*E)| ≤ K*(ξ-v)^2+C*R := by
  have he := Flux.quadratic_error hH hA hB (x+v) (ξ-v)
  unfold Flux.taylorError at he
  rw [show x+v+(ξ-v)=x+ξ by ring] at he
  rw [show H (x+ξ)-(H (x+v)+A (x+v)*T+A (x+v)*E) =
    (H (x+ξ)-H (x+v)-A (x+v)*(ξ-v)) + A (x+v)*(ξ-v-(E+T)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul]
  exact add_le_add he (mul_le_mul (hA' _) h (abs_nonneg _) ((abs_nonneg _).trans (hA' (x+v))))

end KAM.III.History
