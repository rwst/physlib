/-
Copyright (c) 2026 Ralf Stephan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ralf Stephan
-/
module

public import PhyslibAlpha.Relativity.LinearFrameTransformation.Galilean
public import PhyslibAlpha.Relativity.LinearFrameTransformation.Lorentz
public import PhyslibAlpha.Relativity.Poincare.Basic

/-!

# Poincaré transformations and Galilean transformations

The Galilean transformations without a boost are also Poincaré transformations.

## i. Overview

Rotations and reflections of space and translations of time and space belong to the symmetries of
classical mechanics and to those of special relativity. A `GalileanGroup` element acts on time and
space, and a `PoincareGroup` element acts on spacetime. The speed of light relates the two through
`SpaceTime.toTimeAndSpace`.

## ii. Key results

- `PoincareGroup.exists_smul_eq_galileanGroup_smul_of_velocity_eq_zero` : A Galilean transformation
  without a boost acts on spacetime as a Poincaré transformation.

## iii. Table of contents

- A. Galilean transformations without a boost

## iv. References

* None.

-/

@[expose] public section

open EuclideanGroup LinearFrameTransformation Lorentz SpaceTime

namespace PoincareGroup

variable {d : ℕ}

/-!

## A. Galilean transformations without a boost

-/

/-- A Galilean transformation without a boost acts on spacetime as a Poincaré transformation. -/
lemma exists_smul_eq_galileanGroup_smul_of_velocity_eq_zero {g : GalileanGroup d}
    (hg : g.velocity = 0) (c : SpeedOfLight) : ∃ k : PoincareGroup d,
      ∀ x : SpaceTime d, toTimeAndSpace c (k • x) = g • toTimeAndSpace c x := by
  have h := (Vector.isLorentz_iff_toMatrix_mem_lorentzGroup _).1 (isLorentz_toSpaceTime_iff.2
    (PreservesInterval.ofIsometry (K := 1 / c.val ^ 2) (isometryOfOrthogonal g.rotation)))
  refine ⟨⟨(toTimeAndSpace c).symm
    (g.timeTranslation, Space.basis.repr.symm g.spaceTranslation), ⟨_, h⟩⟩, fun x => ?_⟩
  rw [galileanGroup_smul_eq_ofIsometry_add_of_velocity_eq_zero hg, smul_def, map_add,
    ContinuousLinearEquiv.apply_symm_apply, ← (toSpaceTime_eq_smul_iff ⟨_, h⟩).2 rfl x,
    toTimeAndSpace_toSpaceTime]

end PoincareGroup
