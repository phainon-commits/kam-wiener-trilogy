import KAM.III.PairQuietLatticeCut

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.III.Slow

def latticeTail (U J : ℕ) : Set ℤ := {i | (U:ℤ) ∣ i ∧ J < i.natAbs}

theorem lattice_split_cut (U J : ℕ) {f : Seq} (hf : f 0=0) :
    (latticeRetained U J).indicator f + (latticeTail U J).indicator f = Lattice.keep U f := by
  funext i
  by_cases hi : i=0
  · subst i
    simp [latticeRetained,latticeTail,Lattice.keep,Lattice.multiples,hf,Set.indicator]
  by_cases hd : (U:ℤ) ∣ i <;> by_cases hJ : J < i.natAbs <;>
    simp [latticeRetained,latticeTail,Lattice.keep,Lattice.multiples,Set.indicator,hi,hd,hJ,le_of_not_gt]

theorem lattice_delta_bound {ω : ℝ} (u : CF.Pair ω) :
    ‖(((u.q:ℝ)*ω-u.p:ℝ):ℂ)⁻¹‖ ≤ 2*(u.Q:ℝ) := by
  have hx : |(u.q:ℝ)*ω-u.p| = u.x := by
    have h := congrArg abs u.left
    have hε : |(u.ε:ℝ)|=1 := by exact_mod_cast u.sign
    simpa only [abs_mul,hε,one_mul,abs_of_pos u.xp] using h
  rw [norm_inv,Complex.norm_real,Real.norm_eq_abs,hx,inv_le_iff_one_le_mul₀ u.xp]
  have h := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr u.hQ) u.xp.le
  nlinarith only [u.x_lower,h]

theorem lattice_gain_derivative {ω : ℝ} (hw : Irrational ω) (u : CF.Pair ω) (b : Bool)
    {v f : Seq} (he : inverseEquation b ω v=f) {J : ℕ} {A Sf Tv Tf : ℝ} (hE : Energy 0 f A)
    (hf : Mem 0 f) (hv : Mem 0 (D v)) (h0 : f 0=0)
    (hSf : ∀ x : ℝ, ‖eval f x‖ ≤ Sf)
    (hTf : size 0 ((latticeTail u.q J).indicator f) ≤ Tf)
    (hTv : size 0 ((latticeTail u.q J).indicator (D v)) ≤ Tv)
    (hB : ∀ n : ℤ, n.natAbs ≤ J/u.q → |(n:ℝ)| ≤ (u.Q:ℝ)/2)
    (hs : ∀ n : ℤ, n.natAbs ≤ J/u.q → 2*Real.pi*|(n:ℝ)*((u.q:ℝ)*ω-u.p)| ≤ 1)
    (x : ℝ) :
    ‖(u.q:ℂ)⁻¹*eval (Lattice.keep u.q (D v)) x‖ ≤
      2*(u.Q:ℝ)*(Sf+Tf)+(u.q:ℝ)⁻¹*Tv+
        Real.sqrt ((Real.pi^2*(J/u.q:ℕ))^2*((2*(J/u.q)+1:ℕ):ℝ)*(2*A^2)) := by
  have hz : |(x:ℂ).im| ≤ 0 := by simp
  have hU : 0 < u.q := by exact_mod_cast u.qpos
  have hv0 : (D v) 0=0 := by simp [D,Coeff.diagonal_apply,mode]
  have hfs := lattice_split_cut u.q J h0
  have hvs := lattice_split_cut u.q J hv0
  have hfL := (Flow.restrict_set hf (latticeRetained u.q J)).1
  have hfT := (Flow.restrict_set hf (latticeTail u.q J)).1
  have hvL := (Flow.restrict_set hv (latticeRetained u.q J)).1
  have hvT := (Flow.restrict_set hv (latticeTail u.q J)).1
  have hfm : ‖eval ((latticeRetained u.q J).indicator f) x‖ ≤ Sf+Tf := by
    have h := hfL.eval_add hfT hz
    rw [hfs] at h
    rw [show eval ((latticeRetained u.q J).indicator f) (x:ℂ) =
      eval (Lattice.keep u.q f) (x:ℂ)-eval ((latticeTail u.q J).indicator f) (x:ℂ) by rw [h]; ring]
    exact (norm_sub_le ..).trans
      (add_le_add (lattice_average_sup hU hf hSf x le_rfl) ((hfT.eval_bound hz).trans hTf))
  have hvm := (hvT.eval_bound hz).trans hTv
  have hδ := lattice_delta_bound u
  let V := (u.q:ℂ)⁻¹*eval ((latticeRetained u.q J).indicator (D v)) x
  let T := (u.q:ℂ)⁻¹*eval ((latticeTail u.q J).indicator (D v)) x
  let F := (((u.q:ℝ)*ω-u.p:ℝ):ℂ)⁻¹*eval ((latticeRetained u.q J).indicator f) x
  let M := (Real.pi^2*(J/u.q:ℕ))^2*((2*(J/u.q)+1:ℕ):ℝ)*(2*A^2)
  have hR : ‖V-F‖ ≤ Real.sqrt M :=
    (Real.le_sqrt (norm_nonneg _) (by unfold M; positivity)).mpr
      (lattice_jet_remainder hw u b he hE hB hs x)
  have hF : ‖F‖ ≤ 2*(u.Q:ℝ)*(Sf+Tf) := by
    unfold F
    rw [norm_mul]
    exact mul_le_mul hδ hfm (norm_nonneg _) (by positivity)
  have hT : ‖T‖ ≤ (u.q:ℝ)⁻¹*Tv := by
    unfold T
    rw [norm_mul,norm_inv,norm_natCast]
    exact mul_le_mul_of_nonneg_left hvm (inv_nonneg.mpr u.qpos.le)
  rw [← hvs,hvL.eval_add hvT hz,mul_add]
  change ‖V+T‖ ≤ _
  calc
    _ = ‖(F+T)+(V-F)‖ := by congr 1; ring
    _ ≤ ‖F+T‖+‖V-F‖ := norm_add_le _ _
    _ ≤ _ := add_le_add ((norm_add_le ..).trans (add_le_add hF hT)) hR

end KAM.III.History
