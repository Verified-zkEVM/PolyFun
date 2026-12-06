/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Hicks
-/
module

public import Mathlib.Data.FinEnum
import PolyFunInitSweepTestFixtures.Hazard.Decide
import PolyFunInitSweepTestFixtures.Hazard.Initialize
import PolyFunInitSweepTestFixtures.Hazard.Named
import PolyFunInitSweepTestFixtures.Hazard.Noncomputable
import PolyFunInitSweepTestFixtures.Hazard.Opaque
import PolyFunInitSweepTestFixtures.Hazard.Plain
import PolyFunInitSweepTestFixtures.Hazard.Specialised

/-! # Hazard fixture root for initsweep

The two spellings a source-level rule cannot tell apart, the respelling a *name* test
cannot tell apart from a fix, the `initialize` route that has no parameterless value of its
own, and the route that mentions no enumeration at all. `Plain` and `Noncomputable` are
flagged on the same constant — the compiled auxiliary, not the instance; `Named` reaches the
same enumeration through `Pi.instFintype`, which no entry-point name matches; `Initialize` is
flagged on the declaration whose registered initialiser body carries the enumeration;
`Decide` writes no instance at all and enumerates through the `Decidable` instance;
`Opaque` hides its value from the kernel's view and not from the backend; and `Specialised`
has no parameterless constant of its own — its initialiser assigns five specialisations the
compiler lifted out of three functions, which the environment sweep cannot name and the
compiled-declaration sweep can, one per kind of evidence such a name carries.
-/
