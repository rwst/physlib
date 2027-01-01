/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.KinematicalGroup.Basic
public import PhyslibAlpha.SpaceAndTime.SpaceTime.InertialFrame.Poincare

/-!

# The kinematical group of the inertial frames of special relativity

The transformations between the inertial frames of special relativity with a common origin and the
same orientation of time and of spacetime are the elements of `KinematicalGroup.lorentz`.

## i. Overview

The principle of relativity and the isotropy of space restrict the possible transformations between
inertial frames. A `KinematicalGroup` is a group of linear transformations which satisfies these
conditions, and it does not mention the frames themselves. The Lorentz group is one example. This
module shows that it consists of the transformations between actual frames, the inertial frames of
special relativity described by `SpaceTime.InertialFrame`.

For the frames of classical mechanics, which share one absolute time, the corresponding result is
`KinematicalGroup.coe_galilean_eq_setOf_coordChange`.

A kinematical group consists of linear transformations and contains no reflections of time or
space. The frames must therefore have a common origin and the same orientation of time and of
spacetime.

The transformations of a kinematical group act on time and space, and the changes of coordinates act
on spacetime. The speed of light `c` relates the two through `SpaceTime.toTimeAndSpace`.

## ii. Key results

- `KinematicalGroup.mem_lorentz_iff_exists_coordChange` : The elements of `KinematicalGroup.lorentz`
  are the changes of coordinates from a given inertial frame to those with the same origin and the
  same orientation of time and of spacetime.
- `KinematicalGroup.coe_lorentz_eq_setOf_coordChange` : The elements of `KinematicalGroup.lorentz`
  are the changes of coordinates between any two inertial frames with the same origin and the
  same orientation of time and of spacetime.

## iii. Table of contents

- A. The changes of coordinates between inertial frames

## iv. References

* V. Gorini, Linear kinematical groups, Commun. Math. Phys. 21 (1971), 150-163, Section 3,
  pp. 151-152, for the conditions on the frames: a common origin, and the same direction of time and
  parity of the axes.
  <https://doi.org/10.1007/BF01646749>
  [ref: Gorini:1971]

-/

@[expose] public section

open LinearFrameTransformation SpaceTime

namespace KinematicalGroup

variable {d : ℕ}

/-!

## A. The changes of coordinates between inertial frames

-/

/-- For every inertial frame `F` of special relativity, the elements of the Lorentz kinematical
group are the changes of coordinates from `F` to the inertial frames with the same origin and the
same orientation of time and of spacetime. -/
lemma mem_lorentz_iff_exists_coordChange (F : InertialFrame d) {c : SpeedOfLight}
    {L : LinearFrameTransformation d} :
    L ∈ (KinematicalGroup.lorentz d c).toSubgroup ↔ ∃ F' : InertialFrame d,
      F.origin = F'.origin ∧ F.SameTimeOrientation F' ∧ F.SameSpaceTimeOrientation F' ∧
        ∀ x, L (toTimeAndSpace c x) = toTimeAndSpace c (F.coordChange F' x) := by
  constructor
  · rintro ⟨Λ, hΛ, h⟩
    obtain ⟨F', hF', -⟩ := F.existsUnique_poincareChange_eq ⟨0, Λ⟩
    have h1 : F.lorentzChange F' = Λ := congrArg PoincareGroup.lorentz hF'
    obtain ⟨h2, h3⟩ := (F.lorentzChange_mem_restricted_iff F').1 (h1 ▸ hΛ)
    refine ⟨F', (F.poincareChange_translation_eq_zero_iff F').1 (by rw [hF']), h2, h3, fun x => ?_⟩
    rw [h, F.coordChange_eq_poincareChange_smul, hF', PoincareGroup.smul_def, add_zero]
  · rintro ⟨F', h1, h2, h3, h⟩
    refine ⟨F.lorentzChange F', (F.lorentzChange_mem_restricted_iff F').2 ⟨h2, h3⟩, fun x => ?_⟩
    rw [h, F.coordChange_eq_poincareChange_smul, PoincareGroup.smul_def,
      (F.poincareChange_translation_eq_zero_iff F').2 h1, add_zero, F.poincareChange_lorentz]

/-- The elements of the Lorentz kinematical group are exactly the transformations between inertial
frames of special relativity with a common origin and the same orientation of time and of
spacetime. -/
lemma coe_lorentz_eq_setOf_coordChange (d : ℕ) (c : SpeedOfLight) :
    ((KinematicalGroup.lorentz d c).toSubgroup : Set (LinearFrameTransformation d)) =
      {L | ∃ F F' : InertialFrame d,
        F.origin = F'.origin ∧ F.SameTimeOrientation F' ∧ F.SameSpaceTimeOrientation F' ∧
          ∀ x, L (toTimeAndSpace c x) = toTimeAndSpace c (F.coordChange F' x)} := by
  ext L
  exact ⟨fun hL => ⟨_, (mem_lorentz_iff_exists_coordChange (InertialFrame.standard d)).1 hL⟩,
    fun ⟨F, h⟩ => (mem_lorentz_iff_exists_coordChange F).2 h⟩

end KinematicalGroup
