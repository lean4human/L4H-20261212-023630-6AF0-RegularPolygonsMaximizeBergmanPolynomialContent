import AxisMoments
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Set

open Set MeasureTheory Complex
open scoped ENNReal

namespace Bergman

theorem regular_square_moment (center : ℂ) (r phase : ℝ) (hr : 0 < r)
    (hv : volume (interior (convexHull ℝ (Set.range (regularVertices center r phase)))) = 1) :
    ∫ z in interior (convexHull ℝ (Set.range (regularVertices center r phase))),
      ‖z-center‖^2 = (1/6:ℝ) := by
  obtain ⟨a,ha,u,he⟩ := regular_axis center r phase hr
  let L := rotation u
  let f : ℂ → ℂ := fun z => center + L z
  have hmp : MeasurePreserving f volume volume :=
    (measurePreserving_add_left volume center).comp L.measurePreserving
  have hme : MeasurableEmbedding f :=
    (L.toHomeomorph.trans (Homeomorph.addLeft center)).measurableEmbedding
  have him : MeasurableSet (f '' axisSquare a) := by
    apply hme.measurableSet_image.mpr
    rw [←axis_preimage]; exact (measurableSet_Ioo.prod measurableSet_Ioo).preimage Complex.measurableEquivRealProd.measurable
  have hvol : volume (axisSquare a) = 1 := by
    have hh := hmp.measure_preimage him.nullMeasurableSet
    rw [Set.preimage_image_eq _ hme.injective] at hh
    rw [he] at hv
    exact hh.trans hv
  rw [he]
  change (∫ z in f '' axisSquare a, ‖z-center‖^2) = _
  rw [hmp.setIntegral_image_emb hme]
  simpa [f,add_sub_cancel_left] using axis_moment_of_volume_one a ha hvol


end Bergman
