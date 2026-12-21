module

public meta import Lean.Elab.Command
import all Shellsort
import all Shellsort.Association
import all Shellsort.Bridge
import all Shellsort.Chains
import all Shellsort.Claim
import all Shellsort.Counterexample
import all Shellsort.Cuts
import all Shellsort.Defs
import all Shellsort.Draws
import all Shellsort.Execution
import all Shellsort.Half
import all Shellsort.Interlace
import all Shellsort.Inversions
import all Shellsort.LogPasses
import all Shellsort.Moments
import all Shellsort.PassBound
import all Shellsort.Pratt
import all Shellsort.Refinement
import all Shellsort.Rotation
import all Shellsort.Sampling
import all Shellsort.Separation
import all Shellsort.Series
import all Shellsort.SortedBits
import all Shellsort.Transport
import all Shellsort.Triangle
import all Shellsort.Uniform
import all Palomar.Solution

/-! # Axiom audit for the library and the Palomar solution -/

open Lean Elab Command

namespace Audit

meta def permitted : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Check every declaration in the proof modules, including private helpers. -/
elab "#audit" : command => do
  let env ← getEnv
  for m in env.header.moduleNames, data in env.header.moduleData do
    unless (`Shellsort).isPrefixOf m || m == `Palomar.Solution do continue
    for name in data.constNames do
      let axioms ← liftCoreM <| collectAxioms name
      if axioms.any (!permitted.contains ·) then
        throwError m!"Unexpected axiom dependency in {name}, {axioms}"
      if m == `Palomar.Solution && (`ShellsortChallenge).isPrefixOf name then
        logInfo m!"{name} uses {axioms}"

end Audit

#audit
