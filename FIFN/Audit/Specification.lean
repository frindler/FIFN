module

import FIFN.Statements
import Lean.Elab.Command

/-! # Check the import boundary of the public mathematical specification -/

open Lean in
run_cmd do
  let header := (← getEnv).header
  for entry in header.modules, data in header.moduleData do
    let name := entry.module
    if (`FIFN).isPrefixOf name then
      unless (`FIFN.Definitions).isPrefixOf name || (`FIFN.Statements).isPrefixOf name do
        throwError "The specification imports a module outside Definitions and Statements: {name}"
      if (`FIFN.Definitions).isPrefixOf name then
        for dep in data.imports do
          if (`FIFN).isPrefixOf dep.module && !(`FIFN.Definitions).isPrefixOf dep.module then
            throwError "{name} imports {dep.module}; definitions must precede statements"
