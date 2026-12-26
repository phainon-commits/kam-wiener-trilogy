import KAM.III.PairQuietPrefix
import KAM.III.SignedNearOrbit

noncomputable section
namespace KAM.III.History
open KAM.I KAM.II KAM.I.Strip

variable {ω : ℝ} {hw : Irrational ω} (h : Realization hw)
include h

theorem Realization.quiet_return_pair (j S : ℕ) (hq : (blocks j).loud=false)
    (hS : (blocks j).before.curr < S) (hU : S ≤ (blocks j).U.curr) :
    ∃ i, (words j).length ≤ i ∧ i < uIndex j ∧
      CF.den hw i < S ∧ S ≤ CF.den hw (i+1) ∧ CF.den hw (i+1) ≤ 2*S := by
  have h₀ : 0 < S-1 := by
    have h := (blocks j).before_valid.1.trans_le (blocks j).before_valid.2
    omega
  obtain ⟨i,hi,hi'⟩ := CF.bracket hw h₀
  have hstart : (words j).length ≤ i := by
    by_contra! ht
    have hle := den_mono hw (show i+1 ≤ (words j).length by omega)
    rw [← h.previous j] at hle
    omega
  have hend : i < uIndex j := by
    by_contra! ht
    have hle := den_mono hw ht
    rw [← h.U j] at hle
    omega
  refine ⟨i,hstart,hend,by omega,by omega,?_⟩
  have hh := h.quiet_ordinary j i hq hstart hend
  exact_mod_cast (show (CF.den hw (i+1):ℝ) ≤ 2*(S:ℝ) from hh.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (show CF.den hw i ≤ S by omega)) (by norm_num)))

theorem Realization.quiet_nearOrbit (j : ℕ) {S : ℝ} (hq : (blocks j).loud=false)
    (hS : ((blocks j).before.curr:ℝ) < S) (hU : S ≤ ((blocks j).U.curr:ℝ)) (N : ℕ) :
    Nonempty (NearOrbit ω S (2*S) N) := by
  let B := ⌈S⌉₊
  have hSa : 0 < S := (Nat.cast_pos.mpr ((blocks j).before_valid.1.trans_le (blocks j).before_valid.2)).trans hS
  have hB : (blocks j).before.curr < B := (Nat.lt_ceil).2 hS
  have hBU : B ≤ (blocks j).U.curr := Nat.ceil_le.mpr hU
  obtain ⟨n,hn₁,hn₂,hn₃,hn₄,_⟩ := h.quiet_return_pair j B hq hB hBU
  let u := CF.pair hw n
  have hQU : S ≤ u.Q := (Nat.le_ceil S).trans (Nat.cast_le.mpr hn₄)
  have hqS : (u.q:ℝ) < S := Nat.lt_ceil.mp hn₃
  have hQSt : (u.Q:ℝ) ≤ 2*S :=
    (h.quiet_ordinary j n hq hn₁ hn₂).trans (mul_le_mul_of_nonneg_left hqS.le (by norm_num))
  exact ⟨nearOrbit_bounded u hSa hQU hQSt N⟩
omit h in
theorem pair_integer_det (v : CF.Pair ω) :
    v.ε*((v.q:ℤ)*v.P-(v.Q:ℤ)*v.p)=1 := by
  have he : (v.ε:ℝ)*((v.q:ℝ)*v.P-(v.Q:ℝ)*v.p)=1 := by
    linear_combination v.det + (v.Q:ℝ)*v.left + (v.q:ℝ)*v.right
  exact_mod_cast he

omit h in
theorem PairError_left (v : CF.Pair ω) :
    |(v.q:ℝ)*ω-v.p| < 1/(v.Q:ℝ) := by
  have he₁ : |(v.ε:ℝ)| = 1 := by exact_mod_cast v.sign
  have hh := congrArg abs v.left
  rw [abs_mul,he₁,one_mul,abs_of_pos v.xp] at hh
  rw [hh,lt_div_iff₀ v.Qpos,mul_comm]
  exact v.x_upper

omit h in
theorem PairError_right (v : CF.Pair ω) :
    |(v.Q:ℝ)*ω-v.P| < 1/(v.Q:ℝ) := by
  have he₁ : |(v.ε:ℝ)| = 1 := by exact_mod_cast v.sign
  have hh := congrArg abs v.right
  rw [abs_mul,he₁,one_mul,abs_of_pos v.hy,abs_sub_comm] at hh
  have hx : v.x<1/(v.Q:ℝ) := by rw [lt_div_iff₀ v.Qpos,mul_comm]; exact v.x_upper
  exact (hh.trans_lt v.hyx).trans hx

def returnTime {ω : ℝ} (v : CF.Pair ω) (i : ℕ) : ℤ :=
  (v.ε*(v.q:ℤ)*(4*(i:ℤ))) % (v.Q:ℤ)

omit h in
theorem returnTime_spec (v : CF.Pair ω) (i : ℕ) :
    0 ≤ returnTime v i ∧ returnTime v i < v.Q ∧
      (v.Q:ℤ) ∣ returnTime v i*v.P-4*(i:ℤ) := by
  have hQ : 0 < (v.Q:ℤ) := by exact_mod_cast v.hq.trans v.hQ
  let a := v.ε*(v.q:ℤ)*(4*(i:ℤ))
  change 0 ≤ a%(v.Q:ℤ) ∧ a%(v.Q:ℤ) < v.Q ∧ (v.Q:ℤ) ∣ (a%(v.Q:ℤ))*v.P-4*(i:ℤ)
  refine ⟨Int.emod_nonneg _ hQ.ne',Int.emod_lt_of_pos _ hQ,?_⟩
  have he := pair_integer_det v
  have h₁ : (v.Q:ℤ) ∣ a*v.P-4*(i:ℤ) := by
    refine ⟨v.ε*v.p*(4*(i:ℤ)),?_⟩
    unfold a
    linear_combination (4*(i:ℤ))*he
  have h₂ : (v.Q:ℤ) ∣ a%(v.Q:ℤ)-a := ⟨-(a/(v.Q:ℤ)),by
    have hh := Int.emod_add_mul_ediv a (v.Q:ℤ)
    linarith only [hh,show (v.Q:ℤ)*(-(a/(v.Q:ℤ)))= -((v.Q:ℤ)*(a/(v.Q:ℤ))) by ring]⟩
  have h₃ := dvd_add (dvd_mul_of_dvd_left h₂ v.P) h₁
  have hNorm : (a%(v.Q:ℤ)-a)*v.P+(a*v.P-4*(i:ℤ))=(a%(v.Q:ℤ))*v.P-4*(i:ℤ) := by ring
  rwa [hNorm] at h₃

omit h in
theorem returnTime_orbit (v : CF.Pair ω) (i : ℕ) :
    ∃ a : ℤ, |(returnTime v i:ℝ)*ω-a-4*(i:ℝ)/v.Q| ≤ 1/(v.Q:ℝ) := by
  obtain ⟨h₀,h₁,a,ha⟩ := returnTime_spec v i
  have haR : (returnTime v i:ℝ)*v.P-4*(i:ℝ)=(v.Q:ℝ)*a := by exact_mod_cast ha
  have hQ := v.Qpos
  have hh : (returnTime v i:ℝ)*ω-a-4*(i:ℝ)/v.Q =
      ((returnTime v i:ℝ)/v.Q)*((v.Q:ℝ)*ω-v.P) := by
    field_simp [hQ.ne']
    nlinarith only [haR]
  have h₀R : 0 ≤ (returnTime v i:ℝ) := by exact_mod_cast h₀
  have h₁R : (returnTime v i:ℝ) ≤ v.Q := by exact_mod_cast h₁.le
  refine ⟨a,?_⟩
  rw [hh,abs_mul,abs_of_nonneg (div_nonneg h₀R hQ.le)]
  exact (mul_le_of_le_one_left (abs_nonneg _) ((div_le_one₀ hQ).2 h₁R)).trans
    (PairError_right v).le

omit h in
theorem returnTime_grid (v u : CF.Pair ω) (i : ℕ)
    (hq : (v.Q:ℝ)^2 ≤ (u.q:ℝ)*u.Q/2) :
    ∃ J : ℤ, (u.q:ℤ) ∣ J-returnTime v i*u.p ∧
      |(J:ℝ)/u.q-4*(i:ℝ)/v.Q| ≤ 3/(2*(v.Q:ℝ)) ∧
      ∃ a : ℤ, |(J:ℝ)/u.q-((returnTime v i:ℝ)*ω-a)| ≤
        (v.Q:ℝ)/((u.q:ℝ)*u.Q) := by
  obtain ⟨a,ha⟩ := returnTime_orbit v i
  obtain ⟨h₀,h₁,_⟩ := returnTime_spec v i
  let J := returnTime v i*u.p-a*(u.q:ℤ)
  have hU := u.qpos
  have hP := u.Qpos
  have hQ := v.Qpos
  have h₀R : 0 ≤ (returnTime v i:ℝ) := by exact_mod_cast h₀
  have h₁R : (returnTime v i:ℝ) ≤ v.Q := by exact_mod_cast h₁.le
  have hb : |(J:ℝ)/u.q-((returnTime v i:ℝ)*ω-a)| ≤ (v.Q:ℝ)/((u.q:ℝ)*u.Q) := by
    have hh : (J:ℝ)/u.q-((returnTime v i:ℝ)*ω-a) =
      -(((returnTime v i:ℝ)/u.q)*((u.q:ℝ)*ω-u.p)) := by
      unfold J
      push_cast
      field_simp [hU.ne']
      ; ring
    rw [hh,abs_neg,abs_mul,abs_of_nonneg (div_nonneg h₀R hU.le),
      show (v.Q:ℝ)/((u.q:ℝ)*u.Q)=((v.Q:ℝ)/u.q)*(1/(u.Q:ℝ)) by ring]
    exact mul_le_mul (div_le_div_of_nonneg_right h₁R hU.le) (PairError_left u).le
      (abs_nonneg _) (by positivity)
  have hB : (v.Q:ℝ)/((u.q:ℝ)*u.Q) ≤ 1/(2*(v.Q:ℝ)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [hq]
  refine ⟨J,⟨-a,by unfold J; ring⟩,?_,a,hb⟩
  calc
    _ ≤ |(J:ℝ)/u.q-((returnTime v i:ℝ)*ω-a)| +
        |(returnTime v i:ℝ)*ω-a-4*(i:ℝ)/v.Q| := by
      simpa only [sub_add_sub_cancel] using abs_add_le
        ((J:ℝ)/u.q-((returnTime v i:ℝ)*ω-a)) ((returnTime v i:ℝ)*ω-a-4*(i:ℝ)/v.Q)
    _ ≤ 1/(2*(v.Q:ℝ))+1/(v.Q:ℝ) := add_le_add (hb.trans hB) ha
    _ = _ := by ring

omit h in
theorem return_grid_spacing {u q : ℝ} (_hu : 0 < u) (hq : 0 < q)
    {i j : ℕ} (hij : i < j) {J K : ℤ}
    (h₁ : |(J:ℝ)/u-4*(i:ℝ)/q| ≤ 3/(2*q))
    (h₂ : |(K:ℝ)/u-4*(j:ℝ)/q| ≤ 3/(2*q)) :
    ((j:ℝ)-i)/q ≤ (K:ℝ)/u-(J:ℝ)/u ∧
      (K:ℝ)/u-(J:ℝ)/u ≤ 7*((j:ℝ)-i)/q := by
  have hj : (i:ℝ)+1 ≤ j := by exact_mod_cast (Nat.succ_le_of_lt hij)
  have hbound (x a : ℝ) (ha : |x-4*a/q| ≤ 3/(2*q)) : |x*q-4*a| ≤ 3/2 := by
    have hh := mul_le_mul_of_nonneg_right ha hq.le
    rw [← abs_of_pos hq,← abs_mul,abs_of_pos hq] at hh
    rw [show (x-4*a/q)*q=x*q-4*a by field_simp,
      show 3/(2*q)*q=3/2 by field_simp] at hh
    exact hh
  obtain ⟨ha,hb⟩ := abs_le.mp (hbound ((J:ℝ)/u) i h₁)
  obtain ⟨hc,hd⟩ := abs_le.mp (hbound ((K:ℝ)/u) j h₂)
  constructor
  · rw [div_le_iff₀ hq]
    linarith only [hb,hc,hj]
  · rw [le_div_iff₀ hq]
    linarith only [ha,hd,hj]
theorem Realization.quiet_returns (j S R : ℕ) (hq : (blocks j).loud=false)
    (hS : (blocks j).before.curr < S) (hU : S ≤ (blocks j).U.curr)
    (h8 : 8 ≤ (blocks j).U.curr) (hR : 16*R+6 ≤ S) :
    ∃ ell J : ℕ → ℤ,
      (∀ i < R, 0 ≤ ell i ∧ (ell i:ℝ) ≤ 2*(S:ℝ) ∧
        ((blocks j).U.curr:ℤ) ∣ J i-ell i*(CF.pair hw (uIndex j)).p) ∧
      (∀ i < R, |(J i:ℝ)/(blocks j).U.curr| ≤ 1/2 ∧
        ∃ a : ℤ, |(J i:ℝ)/(blocks j).U.curr-((ell i:ℝ)*ω-a)| ≤
          2*(S:ℝ)/(((blocks j).U.curr:ℝ)*(blocks j).P.curr)) ∧
      ∀ i j' : ℕ, i < j' → j' < R →
        ((j':ℝ)-i)/(2*(S:ℝ)) ≤ (J j':ℝ)/(blocks j).U.curr-(J i:ℝ)/(blocks j).U.curr ∧
        (J j':ℝ)/(blocks j).U.curr-(J i:ℝ)/(blocks j).U.curr ≤ 7*((j':ℝ)-i)/S := by
  obtain ⟨n,_,_,_,hbelow,habove⟩ := h.quiet_return_pair j S hq hS hU
  let v := CF.pair hw n
  let u := CF.pair hw (uIndex j)
  let b := blocks j
  have hv : (v.Q:ℝ) ≤ 2*(S:ℝ) := by exact_mod_cast habove
  have hVS : (S:ℝ) ≤ v.Q := by exact_mod_cast hbelow
  have hu : (u.q:ℝ) = b.U.curr := by exact_mod_cast (h.U j).symm
  have hP : (u.Q:ℝ) = b.P.curr := by exact_mod_cast (h.P j).symm
  have h8R : (8:ℝ) ≤ b.U.curr := Nat.cast_le.mpr h8
  have hUU : (S:ℝ) ≤ b.U.curr := Nat.cast_le.mpr hU
  have hc : (v.Q:ℝ)^2 ≤ (u.q:ℝ)*u.Q/2 := by
    have hh := (pow_le_pow_left₀ v.Qpos.le (hv.trans (mul_le_mul_of_nonneg_left hUU (by norm_num))) 2)
    have hd := mul_le_mul_of_nonneg_right h8R (sq_nonneg (b.U.curr:ℝ))
    have he := mul_le_mul_of_nonneg_left b.P_ge_square (show 0 ≤ (b.U.curr:ℝ) from by positivity)
    rw [hu,hP]
    nlinarith only [hh,hd,he]
  choose J hmod herror hshift using returnTime_grid v u (hq := hc)
  refine ⟨returnTime v,J,?_,?_,?_⟩
  · intro i hi
    obtain ⟨h₀,h₁,_⟩ := returnTime_spec v i
    refine ⟨h₀,(show (returnTime v i:ℝ) ≤ v.Q by exact_mod_cast h₁.le).trans hv,?_⟩
    rw [h.U j]
    exact hmod i
  · intro i hi
    rw [← hu,← hP]
    refine ⟨?_,?_⟩
    · have he := herror i
      have hQR : (16:ℝ)*(R:ℝ)+6 ≤ v.Q := (by exact_mod_cast hR : (16:ℝ)*(R:ℝ)+6 ≤ S).trans hVS
      have hIR : (i:ℝ) ≤ R := Nat.cast_le.mpr hi.le
      have hhi : 4*(i:ℝ)/v.Q + 3/(2*(v.Q:ℝ)) ≤ 1/2 := by
        have he' : 4*(i:ℝ)/v.Q + 3/(2*(v.Q:ℝ)) = (4*(i:ℝ)+3/2)/v.Q := by ring
        rw [he',div_le_iff₀ v.Qpos]
        linarith only [hQR,hIR,Nat.cast_nonneg (α:=ℝ) R]
      rw [abs_le] at he ⊢
      have hpos : 0 ≤ 4*(i:ℝ)/v.Q := by positivity
      constructor <;> linarith [he.1,he.2]
    · obtain ⟨a,ha⟩ := hshift i
      exact ⟨a,ha.trans (div_le_div_of_nonneg_right hv (by positivity))⟩
  · intro i j' hij hj'
    rw [← hu]
    obtain ⟨ha,hb⟩ := return_grid_spacing u.qpos v.Qpos hij (herror i) (herror j')
    have hh : (0:ℝ) ≤ (j':ℝ)-i := sub_nonneg.mpr (Nat.cast_le.mpr hij.le)
    refine ⟨?_,?_⟩
    · exact (div_le_div_of_nonneg_left hh v.Qpos hv).trans ha
    · exact hb.trans (div_le_div_of_nonneg_left (mul_nonneg (by norm_num) hh)
        (zero_lt_one.trans_le (Nat.one_le_cast.mpr (by omega : 1 ≤ S))) hVS)
end KAM.III.History
