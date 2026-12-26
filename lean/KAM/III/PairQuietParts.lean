import KAM.III.PairQuietPass

noncomputable section
namespace KAM.III.History
open KAM.I KAM.I.Strip KAM.I.Newton KAM.II KAM.III.Moment KAM.III.Lattice KAM.III.Flow Filter

variable {ω ρ σ τ q p a e x y z m n : ℝ} {hw : Irrational ω} {h : Realization hw}
  {u ξ ζ Z : Strip.Seq} {j U L d : ℕ}

def quietDirectBound (V z : ℝ) := single quietGap*V*(4*z)
def quietRelayBound (p y : ℝ) := translateCost quietGap*earlyCost p*(4*y)
def quietErrorBound (V m e y : ℝ) := single quietGap*V*(16*(m*e)*y)
def quietEarlyBound (V p m x y z : ℝ) :=
  quietRelayBound p y + quietDirectBound V z + quietErrorBound V m x y

variable (w : QuietPassage h j L)
  (s : Entry u ξ Z ((blocks j).U.curr) ((flowWidth L/2)) σ q (earlyCost ((blocks j).P.curr)) x y z m n)
include w s
namespace QuietPassage

theorem direct_est :
    Control 4 ((blocks j).U.curr) (2*quietSpare L) (direct ((blocks j).U.curr) ω u ξ Z)
      (quietDirectBound ((blocks j).U.curr) z) :=
  w.off (by rw [quiet_room_eq]; linarith [quietSpare_pos w.pos]) (s.direct_input ω)

theorem id_est :
    Control 4 ((blocks j).U.curr) (2*quietSpare L) (idirect ((blocks j).U.curr) ω u ξ Z)
      (2*quietDirectBound ((blocks j).U.curr) z) := by
  have hr := quietSpare_pos w.pos
  have hf := s.factor_hybrid (by positivity : 0 ≤ 2*quietSpare L) (by rw [quiet_room_eq]; linarith)
  have hg := (forget_residue w.Upos s.qpos hf).lower w.scale (by decide : 4 ≤ 5) le_rfl
  exact hg.mul (w.direct_est s) (scaled_good w.scale (by positivity))

theorem relay_est :
    Bound (hybrid 5 ((blocks j).U.curr) q (2*quietSpare L)) (Flow.relay ((blocks j).U.curr) ω u ξ Z)
      (quietRelayBound ((blocks j).P.curr) y) :=
  QuietPassage.relay w (by linarith [quietSpare_pos w.pos]) (by rw [quiet_room_eq]; linarith [quietSpare_pos w.pos]) s.qpos (s.relay_input ω)

theorem it_est :
    Bound (hybrid 5 ((blocks j).U.curr) q (2*quietSpare L)) (it ((blocks j).U.curr) ω u ξ Z)
      (2*quietRelayBound ((blocks j).P.curr) y) := by
  have hr := quietSpare_pos w.pos
  exact (s.factor_hybrid (by positivity) (by rw [quiet_room_eq]; linarith)).mul (w.relay_est s)
    (hybrid_good w.Upos s.qpos (by positivity))

theorem error_est (ha : 0 ≤ a) (ht : τ ≤ (flowWidth L/2)) (hb : a + quietSpare L ≤ τ)
    (he : Bound (weight τ) (Lattice.drop ((blocks j).U.curr) ξ) e) :
    Bound (weight a) (inverseOff ((blocks j).U.curr) ω (mismatch ((blocks j).U.curr) ω u ξ Z))
      (quietErrorBound ((blocks j).U.curr) m e y) :=
  w.strip_pass hb (s.difference ω (by linarith [quietSpare_pos w.pos]) ht he)

theorem early_est (hZ : Z = current ω u ξ) :
    Bound (weight (2*quietSpare L)) (Lattice.drop ((blocks j).U.curr) ξ)
      (quietEarlyBound ((blocks j).U.curr) ((blocks j).P.curr) m x y z) := by
  have hh := chart_split s.start hw ((blocks j).U.curr) (s.chart.plain w.scale).1 s.strip_a s.strip_b
  dsimp only at hh
  rw [← hZ] at hh
  have hr := quietSpare_pos w.pos
  have he := w.error_est s (by positivity : 0 ≤ 2*quietSpare L) le_rfl
    (by rw [quiet_room_eq]; linarith) s.init
  have ht := (forget_residue w.Upos s.qpos (w.relay_est s)).plain w.scale
  have hd := (w.direct_est s).plain w.scale
  rw [hh]
  exact ((strip ht.1 ht.2).add (strip hd.1 hd.2) (weight_pos _)).add he (weight_pos _)

theorem final_est (he : Bound (weight (2*quietSpare L)) (Lattice.drop ((blocks j).U.curr) ξ) e) :
    Bound (weight (quietSpare L)) (inverseOff ((blocks j).U.curr) ω (mismatch ((blocks j).U.curr) ω u ξ Z))
      (quietErrorBound ((blocks j).U.curr) m e y) :=
  w.error_est s (quietSpare_pos w.pos).le (by rw [quiet_room_eq]; linarith [quietSpare_pos w.pos]) (by linarith) he

end QuietPassage
end KAM.III.History

