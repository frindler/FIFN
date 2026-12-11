module

import FIFN.Audit.Specification
import FIFN.Proofs
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open Lean in
run_cmd do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (n, _) in env.constants.toList do
    if (`FIFN).isPrefixOf n then
      for ax in (← collectAxioms n) do
        unless allowed.contains ax do
          throwError "{n} depends on the unapproved axiom {ax}"
      checked := checked + 1
  if checked == 0 then throwError "No FIFN declarations were imported"
  logInfo m!"Checked the axiom dependencies of {checked} FIFN declarations."
