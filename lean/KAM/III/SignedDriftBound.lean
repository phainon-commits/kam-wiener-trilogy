import KAM.III.SignedDrift

noncomputable section
namespace KAM.III
open Set

def signedDriftCost (δ B M Ec Eb Ebd Db : ℝ) :=
  Real.exp 1*|B| *M*Ec+M*(2*|B|)*(Real.exp 1*Eb)+
    M*(Real.exp 1*Ebd+δ*(Real.exp 1*Eb)*Db)

theorem signed_proxy_drift_at {A b b' c : ℝ → ℝ}
    {Λ δ B θ x a M Ec Eb Ebd Db : ℝ}
    (hδ : 0 < δ) (hΛ : 0 < Λ) (hB : B ≠ 0) (hθ : θ ≠ 0) (ha : 0 < a)
    (hA : ∀ y, HasDerivAt A (A y*c y) y) (hb : ∀ y, HasDerivAt b (b' y) y)
    (hcoarse : ∀ y ∈ Icc (min x (x+θ)) (max x (x+θ)), A y ∈ Icc a M ∧
      |c y-B| ≤ |B|/2)
    (hδB : |δ*B| ≤ 1) (hδx : |δ*b x| ≤ 1) (hδθ : |δ*b (x+θ)| ≤ 1)
    (hcΔ : |signedDifference θ c x| ≤ Ec) (hbΔ : |signedDifference θ b x| ≤ Eb)
    (hb'Δ : |signedDifference θ b' x| ≤ Ebd) (hDb : |b' x| ≤ Db)
    (hsmall : signedDriftCost δ B M Ec Eb Ebd Db ≤
      Real.exp (-1)*(a/8)*(|B|^3*|θ|)) :
    ∃ D : ℝ, HasDerivAt (signedProxy Λ δ B θ A b) D x ∧
      if 0 < B^3*θ then
        Λ*(Real.exp (-1)*(a/8))*(|B|^3*|θ|) ≤ D ∧
        D ≤ Λ*(4*Real.exp 1*M+Real.exp (-1)*(a/8))*(|B|^3*|θ|)
      else
        -Λ*(4*Real.exp 1*M+Real.exp (-1)*(a/8))*(|B|^3*|θ|) ≤ D ∧
        D ≤ -Λ*(Real.exp (-1)*(a/8))*(|B|^3*|θ|) := by
  let ΔA := signedDifference θ A x
  let ΔE := signedDifference θ (fun y => chordExp δ (b y)) x
  let Δc := signedDifference θ c x
  let Δb' := signedDifference θ b' x
  let T := Real.exp (δ*b (x+θ))*Δb'+(Real.exp (δ*b (x+θ))-Real.exp (δ*b x))*b' x
  let E := chordExp δ B*A (x+θ)*Δc+A (x+θ)*c (x+θ)*ΔE+A (x+θ)*T
  let Q := chordExp δ B*c x*ΔA
  let S := |B|^3*|θ|
  let l := Real.exp (-1)*(a/8)
  let h := 4*Real.exp 1*M
  have hxx : x ∈ Icc (min x (x+θ)) (max x (x+θ)) := ⟨min_le_left _ _,le_max_left _ _⟩
  have hθθ : x+θ ∈ Icc (min x (x+θ)) (max x (x+θ)) := ⟨min_le_right _ _,le_max_right _ _⟩
  have hAc := (hcoarse (x+θ) hθθ).1
  have hM : 0 ≤ M := ha.le.trans (hAc.1.trans hAc.2)
  have hl : 0 ≤ l := by dsimp [l]; positivity
  have hS : 0 ≤ S := by dsimp [S]; positivity
  have hAb : |A (x+θ)| ≤ M := by rw [abs_of_nonneg (ha.le.trans hAc.1)]; exact hAc.2
  obtain ⟨f,hf,hfe⟩ := chordExp_factor hδ hB hδB
  obtain ⟨d,hd,hde⟩ := signed_slope_factor hθ hB ha.le
    (fun y _ => hA y) hcoarse
  obtain ⟨v,hv,hve⟩ := positive_coarse_factor hB (hcoarse x hxx).2
  have hQ : Q=B^3*θ*(f*v*d) := by
    dsimp [Q,ΔA]
    rw [hfe,hve,hde]
    ring
  have hlo : 2*l ≤ f*v*d := by
    have hvd : 1/2*(a/2) ≤ v*d :=
      mul_le_mul hv.1 hd.1 (by positivity) (by linarith [hv.1])
    calc
      _ = Real.exp (-1)*(1/2*(a/2)) := by dsimp [l]; ring
      _ ≤ _ := by
        rw [mul_assoc]
        exact mul_le_mul hf.1 hvd (by positivity) ((Real.exp_pos _).le.trans hf.1)
  have hhi : f*v*d ≤ h := by
    have hvd : v*d ≤ 2*(2*M) :=
      mul_le_mul hv.2 hd.2 (by linarith [hd.1]) (by norm_num)
    calc
      _ = f*(v*d) := by ring
      _ ≤ Real.exp 1*(2*(2*M)) :=
        mul_le_mul hf.2 hvd (mul_nonneg (by linarith [hv.1]) (by linarith [hd.1]))
          (Real.exp_pos _).le
      _ = _ := by dsimp [h]; ring
  have hF : |chordExp δ B| ≤ Real.exp 1*|B| := by
    rw [hfe,abs_mul,abs_of_nonneg ((Real.exp_pos _).le.trans hf.1),mul_comm]
    exact mul_le_mul_of_nonneg_right hf.2 (abs_nonneg _)
  have hcθ : |c (x+θ)| ≤ 2*|B| := by
    have H := abs_add_le (c (x+θ)-B) B
    rw [sub_add_cancel] at H
    linarith [H,(hcoarse (x+θ) hθθ).2,abs_nonneg B]
  have hEb : 0 ≤ Eb := (abs_nonneg _).trans hbΔ
  have heΔ : |ΔE| ≤ Real.exp 1*Eb :=
    (chordExp_lipschitz hδ hδx hδθ).trans (mul_le_mul_of_nonneg_left hbΔ (Real.exp_pos _).le)
  have hT : |T| ≤ Real.exp 1*Ebd+δ*(Real.exp 1*Eb)*Db := by
    dsimp [T]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact add_le_add
      (mul_le_mul (Real.exp_le_exp.mpr (abs_le.mp hδθ).2) hb'Δ (abs_nonneg _) (Real.exp_pos _).le)
      (mul_le_mul ((signed_exp_diff hδ hδx hδθ).trans
          (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbΔ (Real.exp_pos _).le) hδ.le))
        hDb (abs_nonneg _) (by positivity : 0 ≤ δ*(Real.exp 1*Eb)))
  have hE : |E| ≤ l*S := by
    refine le_trans ?_ hsmall
    dsimp [E,signedDriftCost]
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans ?_) ?_)
    · rw [abs_mul,abs_mul,abs_mul,abs_mul]
      exact add_le_add
        (mul_le_mul (mul_le_mul hF hAb (abs_nonneg _) (by positivity)) hcΔ (abs_nonneg _) (by positivity))
        (mul_le_mul (mul_le_mul hAb hcθ (abs_nonneg _) hM) heΔ (abs_nonneg _) (by positivity))
    · rw [abs_mul]
      exact mul_le_mul hAb hT (abs_nonneg _) hM
  have hDer : HasDerivAt (signedProxy Λ δ B θ A b) (Λ*(Q+E)) x := by
    have H := hasDerivAt_signedProxy (Λ := Λ) (B := B) (θ := θ) (x := x) hδ.ne' hA hb
    have he : Λ*(Q+E) = Λ*(chordExp δ B*(c x*ΔA+A (x+θ)*Δc)+
        A (x+θ)*c (x+θ)*ΔE+A (x+θ)*T) := by
      dsimp [Q,E,T,ΔA,ΔE,Δc,Δb']
      ring
    rw [he]
    exact H
  have hSabs : |B^3*θ|=S := by rw [abs_mul,abs_pow]
  refine ⟨Λ*(Q+E),hDer,?_⟩
  by_cases hp : 0 < B^3*θ
  · rw [if_pos hp,hQ,← abs_of_pos hp,hSabs]
    change Λ*l*S ≤ Λ*(S*(f*v*d)+E) ∧ Λ*(S*(f*v*d)+E) ≤ Λ*(h+l)*S
    constructor
    · have H := mul_le_mul_of_nonneg_left hlo hS
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add H (abs_le.mp hE).1) hΛ.le]
    · have H := mul_le_mul_of_nonneg_left hhi hS
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add H (abs_le.mp hE).2) hΛ.le]
  · have hneg : B^3*θ = -S := by rw [← hSabs,abs_of_nonpos (le_of_not_gt hp),neg_neg]
    rw [if_neg hp,hQ,hneg]
    change -Λ*(h+l)*S ≤ Λ*(-S*(f*v*d)+E) ∧ Λ*(-S*(f*v*d)+E) ≤ -Λ*l*S
    constructor
    · have H := mul_le_mul_of_nonneg_right (neg_le_neg hhi) hS
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add H (abs_le.mp hE).1) hΛ.le]
    · have H := mul_le_mul_of_nonneg_right (neg_le_neg hlo) hS
      nlinarith only [mul_le_mul_of_nonneg_left (add_le_add H (abs_le.mp hE).2) hΛ.le]
end KAM.III
