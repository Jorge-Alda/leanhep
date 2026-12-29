import Lean
import LeanHEP.Common.Provenance

/-! Source coordinates for the assessed Lean package. These references are separate
from arXiv line ranges. A citation of a type or definition does not assert existence. -/

namespace LeanHEP.Topics.ContinuumQCD

open Lean

def upstreamRepository := "https://github.com/yang-mills-group/OpenAI-QCD-20261104"
def upstreamCommit := "53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7"

structure LeanSource where
  moduleName : Name
  declaration : Name
  repository : String := upstreamRepository
  commit : String := upstreamCommit
  deriving Repr

/-- Attach this alongside a local result when the primary source is a Lean declaration. -/
structure LeanProvenance where
  localDecl : Name
  sources : List LeanSource
  signedBy : ContributionSignature
  deriving Repr

/-- Reject references to another package revision, a missing declaration, a declaration
from a different module, or a declaration with nonstandard axiom dependencies. -/
def checkSource (ref : LeanSource) : Elab.Command.CommandElabM Unit := do
  unless ref.repository == upstreamRepository && ref.commit == upstreamCommit do
    throwError "unexpected source for {ref.declaration}"
  let env ← getEnv
  let some idx := env.getModuleIdx? ref.moduleName
    | throwError "missing module {ref.moduleName}"
  unless env.getModuleIdxFor? ref.declaration == some idx do
    throwError "{ref.declaration} is not defined by {ref.moduleName}"
  for ax in ← collectAxioms ref.declaration do
    unless #[`propext, `Classical.choice, `Quot.sound].contains ax do
      throwError "{ref.declaration} uses {ax}"

/-- Check the lock file seen by the package that imports this module. -/
def checkPin (text : String) : Except String Unit := do
  let manifest ← Json.parse text
  let packages ← (← manifest.getObjVal? "packages").getArr?
  let some pkg := packages.find? fun p => (p.getObjVal? "name").toOption == some (.str "bootstrap_B")
    | throw "missing bootstrap_B dependency"
  for (key, value) in [("url", upstreamRepository ++ ".git"), ("rev", upstreamCommit), ("subDir", "proof")] do
    unless (← pkg.getObjVal? key) == .str value do throw s!"unexpected bootstrap_B {key}"

end LeanHEP.Topics.ContinuumQCD
