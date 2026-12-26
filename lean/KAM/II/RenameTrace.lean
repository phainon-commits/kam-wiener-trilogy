import KAM.II.RenameCosts

noncomputable section
namespace KAM.II
open I I.Strip I.Newton

theorem inverse_right_at {ρ R : ℝ} {w v : Strip.Seq} (hw : Mem R w)
    (hv : Mem ρ v) (hR : ρ+size ρ v≤R) (hfix : compose w v=v)
    {z : ℂ} (hz : |z.im|≤ρ) :
    Newton.lift v z - eval w (Newton.lift v z) = z := by
  have he := eval_compose hv (hw.restrict hR).1 hz
  rw [hfix] at he
  change z+eval v z-eval w (z+eval v z)=z
  rw [← he,add_sub_cancel_right]

theorem inverse_bound_im {ρ : ℝ} {v : Strip.Seq} (hv : Mem ρ v)
    {z : ℂ} (hz : |z.im|≤ρ) : |(Newton.lift v z).im|≤ρ+size ρ v := by
  rw [Newton.lift,Complex.add_im]
  exact (abs_add_le _ _).trans
    (add_le_add hz ((Complex.abs_im_le_norm _).trans (hv.eval_bound hz)))

theorem inverse_separation {R T : ℝ} {w : Strip.Seq}
    (hw : Mem R w) (hd : Mem R (D w)) (hT : T<R) (hs : size R (D w)<1)
    {x y : ℂ} (hx : |x.im|≤T) (hy : |y.im|≤T)
    (he : x-eval w x=y-eval w y) : x=y := by
  have hinc := Newton.increment (w := eval w) (b := eval (D w)) (B := size R (D w))
    (tube_convex T) (fun z hz => hw.hasDeriv ((show |z.im|≤T from hz).trans_lt hT))
    (fun z hz => hd.eval_bound ((show |z.im|≤T from hz).trans hT.le)) hy hx
  have he' : eval w x-eval w y=x-y := by linear_combination -he
  rw [he'] at hinc
  have hn : ‖x-y‖=0 := by
    apply le_antisymm _ (norm_nonneg _)
    by_contra! hp
    exact (not_le_of_gt (mul_lt_of_lt_one_left hp hs)) hinc
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- Recentring after the inverse is exactly equivalent to subtracting
the weighted mean from the correction before taking its inverse. -/
theorem recentered_candidate_eq {ρ ρ' R : ℝ} {u w v z : Strip.Seq}
    (hρ : 0 < ρ) (hρ' : 0 ≤ ρ') (hRρ : ρ≤R)
    (hu : Mem R u) (hdu : Mem R (D u)) (hu0 : u 0=0)
    (hw : Mem R w) (hd : Mem R (D w))
    (hsmall : size R w<ρ) (hD : size R (D w)<1)
    (hv : Mem ρ v) (hvB : size ρ v<R-ρ) (hvfix : compose w v=v)
    (hz : Mem ρ' z) (hzB : ρ'+size ρ' z<R) (hzfix : compose (normalizeWave u w) z=z)
    (hc : ‖lagrangeCenter u w‖≤ρ) :
    recenter (candidate u v) = candidate u z := by
  let c := lagrangeCenter u w
  let A := candidate u v
  have hρv : ρ+size ρ v<R := by linarith
  have hA : Mem ρ A :=
    (hv.add ((compose_on_ball hρ.le (by rwa [show ρ+(R-ρ)=R by ring]) hv hvB.le).1)).1
  have hZ : Mem ρ' (candidate u z) :=
    (hz.add (compose_bound hz hρ' (hu.restrict hzB.le).1).1).1
  have hcA : A 0=c := by
    change candidate u v 0=c
    rw [candidate_mean hρ hRρ hu hdu hw hd hsmall hD hv hvB hvfix,hu0,zero_add]
    rfl
  have hAR : Mem (0+ρ) A := by rw [zero_add]; exact hA
  have hRc := ((shift_cost hAR (c := -c) (by simpa using hc)).1.sub (mem_spike 0 0 c)).1
  have hRA : Mem 0 (recenter A) := by
    simpa only [recenter,hcA] using hRc
  apply hRA.eval_ext hZ le_rfl hρ'
  intro x
  let a := Newton.lift v ((x : ℂ)-c)
  let b := Newton.lift z x
  have hxρ : |((x : ℂ)-c).im|≤ρ := by
    simpa only [zero_add] using moved_argument (x := (x : ℂ)) (c := c) (r := 0) (by simp) hc
  have hxρ' : |((x : ℂ)).im|≤ρ' := by simpa using hρ'
  have haB : |a.im|≤ρ+size ρ v := inverse_bound_im hv hxρ
  have hbB : |b.im|≤ρ'+size ρ' z := inverse_bound_im hz hxρ'
  have ha : a-eval w a=(x : ℂ)-c := inverse_right_at hw hv hρv.le hvfix hxρ
  have hw' := (normalizeWave_mem (hρ.le.trans hRρ) hdu hw).1
  have hb : b-eval w b=(x : ℂ)-c := by
    have h' := inverse_right_at hw' hz hzB.le hzfix hxρ'
    change b - eval (normalizeWave u w) b = x at h'
    rw [normalizeWave,hw.eval_sub (mem_spike _ _ _) (hbB.trans hzB.le),eval_const] at h'
    change b - (eval w b-c) = (x : ℂ) at h'
    linear_combination h'
  have hab : a=b := inverse_separation hw hd (max_lt hρv hzB) hD
    (haB.trans (le_max_left _ _)) (hbB.trans (le_max_right _ _)) (ha.trans hb.symm)
  have hf := recenter_eval hAR (by rw [hcA]; exact hc) (x:ℂ) (by simp)
  have hfa := candidate_eval (u := u) (v := v) (s := R-ρ) hρ.le (by rwa [show ρ+(R-ρ)=R by ring]) hv hvB.le hxρ
  have hfb := candidate_eval (u := u) (v := z) (s := size ρ' z) hρ' (hu.restrict hzB.le).1 hz le_rfl hxρ'
  change Newton.lift A (((x : ℂ)-c)) = Newton.lift u a at hfa
  change Newton.lift (candidate u z) x=Newton.lift u b at hfb
  rw [hcA,hfa,hab,← hfb] at hf
  exact add_left_cancel hf

end KAM.II
