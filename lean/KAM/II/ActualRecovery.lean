import KAM.II.ActualColumn
import KAM.II.ActualLimit
import KAM.II.RecoveryInput
import KAM.II.RecoveryCutoff

/-! Recovery in actual weighted coordinates with an arbitrary observation filter. -/
noncomputable section
namespace KAM.II
open KAM.I Shell Recovery
open Wiener (X proj)

def actualJ (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t : ℝ) :=
  J (actual ω r s) (proj N) ok t

def actualB (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t : ℝ) :=
  B (actual ω r s) (proj N) ok t

def actualLambda (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t : ℝ) :=
  Lambda (Hidden.v (N := N) ω r s) (proj N) ok t

def actualLimited (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t : ℝ) (keep : Hidden N → Prop) :=
  limited (Hidden.v ω r s) (proj N) ok t (rho ω (r-s) N) keep

variable {ω τ γ C r s t D : ℝ} {N : ℕ} {ok : X → Prop}

structure ColumnBounds (ω r s : ℝ) (N : ℕ) (ok : X → Prop) (t D : ℝ) : Prop where
  nonneg : 0 ≤ D
  single : ∀ g, observed (proj N) ok t g → ∀ (i : Hidden N) (z : ℝ), |z| ≤ t-‖g‖ →
    ‖Hidden.v ω r s (g+z • i.H) i - Hidden.v ω r s g i‖ ≤ D*t*rho ω (r-s) N
  compare : ∀ (i : Hidden N) (x : X), ‖x‖ ≤ t → proj i.L x = x → ok (proj N x) →
    ‖Hidden.v ω r s x i‖ ≤ max (rho ω (r-s) N) ‖Hidden.v ω r s (proj N x) i‖ +
      D*t*rho ω (r-s) N

namespace ColumnBounds
variable (b : ColumnBounds ω r s N ok t D) (a : Assumptions ω τ γ r s)
  (h : Regime ω τ γ C r) (ht : 0 < t) (hs : t ≤ small τ C r) (ho : ok 0)
include b a h ht hs

theorem paths (f : X) (hf : feasible (proj N) ok t f) :
    Nonempty (TailPath (actual ω r s) Hidden.H (Hidden.v (N:=N) ω r s) (proj N f) f t
      (rho ω (r-s) N) (D*t*rho ω (r-s) N)) :=
  (real_prefix N).path (column_at a h hs) b.compare f hf (actual_limit a h ht hs hf.1)

include ho

theorem tests : Tests (actual ω r s) (proj N) ok Hidden.H (Hidden.v (N:=N) ω r s)
    t (rho ω (r-s) N) (D*t*rho ω (r-s) N) :=
  (real_prefix N).tests ht ho (actual_bounded a h ht hs) (column_rho a h N)
    (mul_nonneg (mul_nonneg b.nonneg ht.le) (a.rho_pos N).le) (column_at a h hs) b.single

theorem recovery :
    t*actualLambda ω r s N ok t - D*t^2*rho ω (r-s) N ≤ actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ t*actualLambda ω r s N ok t + D*t^2*rho ω (r-s) N :=
  (real_prefix N).recovery ht ho (actual_bounded a h ht hs) (column_rho a h N)
    (mul_nonneg (mul_nonneg b.nonneg ht.le) (a.rho_pos N).le)
    (column_at a h hs) b.single b.compare (fun _ => actual_limit a h ht hs)

theorem relative (hd : D*t ≤ 1/2) :
    actualB ω r s N ok t ≤ (1+4*D*t)*actualJ ω r s N ok t :=
  Recovery.relative (b.tests a h ht hs ho) (b.paths a h ht hs) b.nonneg hd

theorem cutoff (keep : Hidden N → Prop) (hi : ∀ g, observed (proj N) ok t g →
    ∀ i, ¬keep i → ‖Hidden.v ω r s g i‖ ≤ rho ω (r-s) N + D*t*rho ω (r-s) N) :
    t*actualLimited ω r s N ok t keep - 2*D*t^2*rho ω (r-s) N ≤ actualJ ω r s N ok t ∧
    actualJ ω r s N ok t ≤ actualB ω r s N ok t ∧
    actualB ω r s N ok t ≤ t*actualLimited ω r s N ok t keep + 2*D*t^2*rho ω (r-s) N :=
  uniform_limited (b.tests a h ht hs ho) (b.paths a h ht hs) keep hi

end ColumnBounds
end KAM.II
