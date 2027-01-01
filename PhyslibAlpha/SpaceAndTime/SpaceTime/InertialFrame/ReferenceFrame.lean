/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.Poincare.Galilean
public import PhyslibAlpha.SpaceAndTime.ReferenceFrame.Galilean
public import PhyslibAlpha.SpaceAndTime.SpaceTime.InertialFrame.Poincare

/-!

# Inertial frames of classical mechanics and of special relativity

An inertial orthonormal frame of classical mechanics is an inertial frame of special relativity
exactly if it is at rest relative to the standard frame.

## i. Overview

`ClassicalMechanics.ReferenceFrame` and `SpaceTime.InertialFrame` both assign coordinates to events.
The frames of the first kind share one absolute time, and each frame of the second kind has a time
of its own. This module determines which inertial orthonormal frames of classical mechanics assign
the same coordinates to all events as some inertial frame of special relativity. These are the
frames with velocity zero.

The velocity of a frame of classical mechanics refers to the time and space of `TimeAndSpace`, which
are the time and space of the standard frame of special relativity.

The proof compares the time which a clock at rest in the frame measures with the interval between
two events at this clock. The interval is the same in every inertial frame of special relativity.

## ii. Key results

- `SpaceTime.InertialFrame.interval_eventCoord_sub_eventCoord` : The interval between two events is
  the same in every inertial frame of special relativity.
- `SpaceTime.InertialFrame.exists_eventCoord_eq_iff_velocity_eq_zero` : An inertial
  orthonormal frame of classical mechanics is an inertial frame of special relativity exactly if it
  is at rest relative to the standard frame.

## iii. Table of contents

- A. The interval between two events
- B. The common frames of classical mechanics and special relativity

## iv. References

* None.

-/

@[expose] public section

open ClassicalMechanics LinearFrameTransformation

namespace SpaceTime.InertialFrame

variable {d : ℕ}

/-!

## A. The interval between two events

-/

/-- The interval between two events, computed from their coordinates in an inertial frame of special
relativity, is the same in every such frame. -/
lemma interval_eventCoord_sub_eventCoord (F : InertialFrame d) (c : SpeedOfLight)
    (x y : SpaceTime d) :
    interval (1 / c.val ^ 2)
        (toTimeAndSpace c (F.eventCoord x) - toTimeAndSpace c (F.eventCoord y)) =
      interval (1 / c.val ^ 2) (toTimeAndSpace c x - toTimeAndSpace c y) := by
  have h := F.minkowskiProduct_components (x - y) (x - y)
  rwa [← eventCoord_sub_eventCoord, minkowskiProduct_self_eq c, minkowskiProduct_self_eq c,
    map_sub, map_sub, mul_right_inj' (pow_ne_zero 2 c.val_ne_zero)] at h

/-!

## B. The common frames of classical mechanics and special relativity

-/

/-- An inertial orthonormal frame of classical mechanics assigns the same coordinates to all events
as some inertial frame of special relativity exactly if its velocity is zero, that is, if it is at
rest relative to the standard frame `ClassicalMechanics.ReferenceFrame.standard`. -/
lemma exists_eventCoord_eq_iff_velocity_eq_zero {R : ReferenceFrame d} (h : R.IsInertial)
    (ho : R.Orthonormal) (c : SpeedOfLight) :
    (∃ F : InertialFrame d, ∀ x,
      toTimeAndSpace c (F.eventCoord x) = R.eventCoord (toTimeAndSpace c x)) ↔
        h.velocity = 0 := by
  constructor
  · rintro ⟨F, hF⟩
    let e (t : ℝ) : SpaceTime d :=
      (toTimeAndSpace c).symm (R.timeEquiv t, R.origin (R.timeEquiv t))
    have h1 (t : ℝ) : toTimeAndSpace c (F.eventCoord (e t)) = (⟨t⟩, 0) := by
      rw [hF, ContinuousLinearEquiv.apply_symm_apply, ho.eventCoord_eq]
      simp
    have h2 := F.interval_eventCoord_sub_eventCoord c (e 1) (e 0)
    rw [h1, h1, ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply,
      interval_eq, interval_eq] at h2
    have h3 := h.origin_vsub_eq (R.timeEquiv 0) (R.timeEquiv 1)
    have h5 : (R.timeEquiv 1).val - (R.timeEquiv 0).val = 1 := by
      rw [← Time.vsub_eq_val, R.timeEquiv_vsub_timeEquiv, sub_zero]
    have h4 : R.origin (R.timeEquiv 1) = R.origin (R.timeEquiv 0) := by
      simpa [h5, eq_comm (a := (1 : ℝ)), sub_eq_zero] using h2
    simpa [h4, R.timeEquiv_vsub_timeEquiv] using h3.symm
  · intro hv
    have hs := ReferenceFrame.standard_isInertial (d := d)
    have hso := ReferenceFrame.standard_orthonormal (d := d)
    obtain ⟨k, hk⟩ := PoincareGroup.exists_smul_eq_galileanGroup_smul_of_velocity_eq_zero
      (g := ReferenceFrame.galileanChange hs hso h ho)
      (by rw [ReferenceFrame.galileanChange_velocity, hv,
        ReferenceFrame.standard_velocity, sub_zero, map_zero]) c
    refine ⟨(standard d).transform k, fun x => ?_⟩
    rw [transform_eventCoord, standard_eventCoord, Equiv.refl_apply, hk,
      ← ReferenceFrame.coordChange_eq_galileanChange_smul, ReferenceFrame.standard_coordChange]

end SpaceTime.InertialFrame
