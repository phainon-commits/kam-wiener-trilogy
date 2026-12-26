import KAM.III.SharpMiddlePath

/-! Exactly complementary projections of the integrated middle path. -/
noncomputable section
namespace KAM.III.Sharp
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.II.Transfer
open Wiener (X proj)
open scoped ComplexConjugate

variable {ω J M C ρ T t A : ℝ} {P Q L N : ℕ} {F B u b : Strip.Seq} {d : ℤ → ℝ} {f : X}

variable {hw : Irrational ω} {j : ℕ}

open Profile

def picked (P : ℕ) (F : Strip.Seq) (i : ℤ) : ℂ := if i ∈ rows P then F i else 0

theorem picked_mem (P : ℕ) (F : Strip.Seq) : Mem 0 (picked P F) :=
  summable_of_ne_finset_zero (s:=rows P) (fun i hi => by
    simp only [Strip.mass,picked,if_neg hi,norm_zero,mul_zero])

theorem pick_away (ha : Bound (away P) F A) (x : ℝ) :
    |(eval F x).re-(eval (picked P F) x).re| ≤ A := by
  have hu : Bound (fun _ => 1) (F-picked P F) A := by
    intro s
    apply le_trans _ (ha s)
    apply le_of_eq
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hh : i ∈ rows P <;> simp [Pi.sub_apply,picked,away,hh]
  obtain ⟨hr,hh⟩ := hu.unit
  have hv := picked_mem P F
  have hm : Mem 0 F := by
    have hm := (hr.add hv).1
    rwa [sub_add_cancel] at hm
  have hz : |(x:ℂ).im| ≤ 0 := by simp
  rw [← Complex.sub_re,← hm.eval_sub hv hz]
  exact (Complex.abs_re_le_norm _).trans ((hr.eval_bound hz).trans hh)

def profileSeq (P L : ℕ) (F : Strip.Seq) (n : ℤ) :=
  ((2*Real.pi*(L:ℝ):ℝ):ℂ)*F (n*(P:ℤ))

theorem profileSeq_real (P L : ℕ) (hr : RealSeq F) : RealSeq (profileSeq P L F) := by
  intro n
  rw [profileSeq,profileSeq,neg_mul,hr,map_mul,Complex.conj_ofReal]

def profile (P L : ℕ) (F : Strip.Seq) (hr : RealSeq F) : Phase :=
  projectPhase (depth P) (profileSeq P L F) (profileSeq_real P L hr)

theorem profile_eq (P L : ℕ) (hr : RealSeq F) (n : ℤ) :
    (profile P L F hr).seq n =
      if n ∈ resonantBand (depth P) then profileSeq P L F n else 0 := by
  change phaseProjection _ _ n = _
  simp only [phaseProjection,mem_resonantBand]

theorem profile_cost (hp : 0 < P) (L : ℕ) (hr : RealSeq F) (ha : Bound (priced P) F A) :
    (profile P L F hr).cost ≤ 2*Real.pi*(L:ℝ)*A := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (ha (rows P)) (by positivity))
  unfold Phase.cost Wiener.size
  rw [tsum_eq_sum (s:=resonantBand (depth P)) (fun n hn =>
    by rw [profile_eq,if_neg hn,norm_zero,mul_zero])]
  rw [rows,Finset.sum_image (inj_rows hp).injOn,Finset.mul_sum]
  apply le_of_eq
  refine Finset.sum_congr rfl fun n hn => ?_
  rw [profile_eq,if_pos hn,priced_eq hp hn,profileSeq,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 2*Real.pi*(L:ℝ))]
  ring

end KAM.III.Sharp
