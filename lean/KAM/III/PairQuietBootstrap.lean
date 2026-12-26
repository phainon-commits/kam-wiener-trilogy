import KAM.III.PairQuietAnalytic
import KAM.III.FlowUniform

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Flow
open Wiener (X proj)

variable {ω C S ρ B : ℝ} {hw : Irrational ω} {f g : X} {L : ℕ} {u v : Seq}

theorem Realization.axis_displacement (h : Realization hw) (reg : Shell.Regime ω 2 1 C r) (j : ℕ)
    (hl : 0 < L) (hm : (L:ℝ) ≤ High.M (blocks j).P.curr) (hf : proj L f = f) (hg : proj L g = g)
    (ht : ‖g‖+‖f-g‖ ≤ Shell.small 2 C r) (hs : 1 ≤ S) (ha : Away S (f-g)) :
    let v := axis ω r 0 f-axis ω r 0 g
    Mem (Slow.width L) v ∧ size (Slow.width L) v ≤
      High.costD 0*((blocks j).P.curr:ℝ)^2*unitStep S f g := by
  let H := f-g
  have hH : proj L H = H := by dsimp [H]; rw [map_sub,hf,hg]
  have hn (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) :
      ‖g+y • H‖ ≤ Shell.small 2 C r := by
    refine (norm_add_le _ _).trans ((add_le_add_right ?_ _).trans ht)
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) ((abs_le.mpr hy).trans_eq (by norm_num))
  have he (y : ℝ) : proj L (g+y • H) = g+y • H := by rw [map_add,map_smul,hg,hH]
  let u := fun y : ℝ => axis ω r 0 (g+y • H)
  let v := fun y : ℝ => Jet.unpack 0 (column ω r 0 (g+y • H) H)
  have hd (y : ℝ) (hy : y ∈ Set.Icc (-|(1:ℝ)|) |(1:ℝ)|) (i : ℤ) :
      HasDerivAt (fun a => u a i) (v y i) y :=
    (readRow 0 i).hasFDerivAt.comp_hasDerivAt y
      (Recovery.shift_deriv (column_derivative reg hw le_rfl hl (hn y hy) (he y) hH))
  obtain ⟨b,hb,hcost,hbe⟩ := h.high_prefix j (Nat.cast_pos.mpr hl) hm
  have hc : SingleCost ω _ _ := hcost.singleCost hw (Nat.one_le_cast.mpr hl) hb
    (by norm_num : (0:ℝ) ≤ 8) (by norm_num : (0:ℝ) < 1/128)
  have hu := strip_path (ρ := (1/64:ℝ)/L) (B := Slow.cost 8 * b^2 * unitStep S f g)
    hd (by
      intro y hy
      obtain ⟨hv,hv'⟩ := column_each reg hw le_rfl hl (hn y hy) (he y) hH hc
      refine ⟨hv,(hv'.trans (mul_le_mul_of_nonneg_left (force_bound hl hH hs ha)
        (by positivity))).trans_eq ?_⟩
      unfold Slow.cost unitStep forceCost
      dsimp [H]
      ring)
  simp only [u,H,zero_smul,add_zero,one_smul,add_sub_cancel,abs_one,mul_one] at hu
  have he' : Slow.width L ≤ (1/64:ℝ)/L :=
    div_le_div_of_nonneg_right (by norm_num) (by positivity)
  obtain ⟨ha,h₁⟩ := hu.1.restrict he'
  exact ⟨ha,(h₁.trans hu.2).trans_eq (by rw [hbe,High.costD]; ring)⟩

theorem Realization.prefix_inverse (h : Realization hw) (j : ℕ)
    (hp : 0 < ρ) (he : u-translate (-ω) u = v) (hv : Mem ρ v)
    (hb : ∀ z ∈ tube ρ, ‖eval v z‖ ≤ B) :
    size ρ ((Flow.early (blocks j).P.curr).indicator u) ≤ Flow.invCost*((blocks j).P.curr:ℝ)*B := by
  let P := (blocks j).P.curr
  have hP : 0 < P := (blocks j).P_valid.1.trans_le (blocks j).P_valid.2
  have hp₁ : 0 < (P:ℝ) := by exact_mod_cast hP
  have hd := prefix_sum (B := P-1) hw (pow_pos hp₁ 2) (fun i hi hi' => by
    have hiP : i < CF.den hw (uIndex j+1) := by rw [← h.P j]; change i<P; omega
    simpa only [← h.P j] using High.before_den hw hi hiP)
  have hC := Real.sqrt_pos_of_pos spacingConstant_pos
  have hs (t : Finset ℤ) (ht : ∀ k ∈ t, k ∈ Flow.early P) :
      ∑ i ∈ t, ((chord ω i)⁻¹)^2 ≤ (Real.sqrt spacingConstant * (P:ℝ))^2 := by
    rw [mul_pow,Real.sq_sqrt spacingConstant_pos.le]
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)).trans hd
    exact fun k hk => (Wiener.mem_indices _ _).mpr (Nat.le_sub_one_of_lt (ht k hk).2)
  have hh := energy_open hp (fun _ _ hr => (hv.restrict hr.le).1) (fun z hz => hb z hz.le)
  have hu (k) (hk : k ∈ Flow.early P) :
      mass (ρ-0) ((Flow.early P).indicator u) k ≤ (chord ω k)⁻¹ * mass ρ v k := by
    rw [sub_zero,← Flow.backward_mass hk.1 hw he,mass,Set.indicator_of_mem hk]
    exact le_rfl
  have hz (k) (hk : k ∉ Flow.early P) : (Flow.early P).indicator u k = 0 :=
    Set.indicator_of_notMem hk _
  have ha := hh.of_bound (mul_pos hC hp₁).le (fun i => (chord ω i)⁻¹) hs hu hz
  simpa only [sub_zero,Flow.invCost,← mul_assoc,P] using ha.2

theorem stay_below {Q : ℝ → ℝ → Prop} {b d v : ℝ}
    (hb : 0 < b) (hd : 0 ≤ d) (he : Q 0 0)
    (hex : ∀ y ∈ Set.Icc (0:ℝ) 1, ∃ a, Q y a)
    (hrough : ∀ y z a c, 0 ≤ y → y ≤ z → z ≤ 1 → Q y a → Q z c → c ≤ d*(z-y)+a)
    (hclose : ∀ y ∈ Set.Icc (0:ℝ) 1, ∀ a, Q y a → a ≤ b → a ≤ b/2)
    (hv : Q 1 v) : v ≤ b/2 := by
  obtain ⟨n,hn⟩ := exists_nat_gt (2*d/b)
  have hn' := lt_of_le_of_lt (div_nonneg (by positivity) hb.le) hn
  have hi : d*(n:ℝ)⁻¹ ≤ b/2 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hn']
    have h := ((div_lt_iff₀ hb).mp hn).le
    linarith only [h]
  have h (k : ℕ) (hk : k ≤ n) : ∃ a, Q (k/n) a ∧ a ≤ b/2 := by
    induction k with
    | zero => exact ⟨0,by simpa using he,by linarith only [hb]⟩
    | succ k ih =>
      obtain ⟨a,ha,hab⟩ := ih (by omega)
      have h₁ : (0:ℝ) ≤ (k:ℝ)/n := by positivity
      have h₂ : (k:ℝ)/n ≤ ((k+1:ℕ):ℝ)/n :=
        div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k) hn'.le
      have h₃ : ((k+1:ℕ):ℝ)/n ≤ 1 := (div_le_one hn').mpr (by exact_mod_cast hk)
      obtain ⟨c,hc⟩ := hex _ ⟨h₁.trans h₂,h₃⟩
      have hc' := hrough _ _ _ _ h₁ h₂ h₃ ha hc
      have heq : ((k+1:ℕ):ℝ)/n-(k:ℝ)/n = (n:ℝ)⁻¹ := by push_cast; ring
      rw [heq] at hc'
      exact ⟨c,hc,hclose _ ⟨h₁.trans h₂,h₃⟩ c hc (by linarith only [hi,hab,hc'])⟩
  obtain ⟨a,ha,ha'⟩ := h n le_rfl
  rw [div_self hn'.ne'] at ha
  exact (by simpa only [sub_self,mul_zero,zero_add] using hrough 1 1 a v zero_le_one le_rfl le_rfl ha hv : v ≤ a).trans ha'

end KAM.III.History
