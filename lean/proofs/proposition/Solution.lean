import Target
import ContentBounds
import SquareBound

open MeasureTheory Complex Set

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  unfold wishpool_target_prop at h
  obtain ⟨R,_,hvol,⟨center,r,phase,hr,hR⟩,hmax⟩ := h 4 1 (by norm_num) (by norm_num)
  have hle := (hmax Bergman.trapezoid
    ⟨Bergman.vertex,Bergman.vertex_injective,Bergman.vertex_extreme,Bergman.trapezoid_hull⟩
    Bergman.volume_trap).1
  change Bergman.contentSq Bergman.trapezoid ≤ Bergman.contentSq R at hle
  change R = interior (convexHull ℝ (Set.range (Bergman.regularVertices center r phase))) at hR
  have hu : Bergman.contentSq R ≤ 1/6 := by
    rw [hR] at hvol ⊢
    calc
      _ ≤ ∫ z in interior (convexHull ℝ (Set.range (Bergman.regularVertices center r phase))), ‖z-center‖^2 :=
        Bergman.contentSq_le_const _ _
      _ = _ := Bergman.regular_square_moment center r phase hr hvol
  have hl := Bergman.trapezoid_content_lower
  linarith
