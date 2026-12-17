/-
Copyright (c) 2026 LeanHEP Contributors. All rights reserved.
Released under Apache 2.0 license.
-/
import Mathlib.Tactic.Lemma

namespace LeanHEP

/-- Reasoning effort tier reported by a contributor's AI agent session. -/
inductive ReasoningEffort where
  | minimal
  | low
  | medium
  | high
  | xhigh
  | max
  | ultra
  | unknown
  deriving DecidableEq, Repr, Inhabited

namespace ReasoningEffort

/-- Canonical lowercase string representation matching JSON/YAML schemas. -/
def asString : ReasoningEffort → String
  | .minimal => "minimal"
  | .low => "low"
  | .medium => "medium"
  | .high => "high"
  | .xhigh => "xhigh"
  | .max => "max"
  | .ultra => "ultra"
  | .unknown => "unknown"

end ReasoningEffort

/-- Mandatory attribution signature attached to every citizen-science contribution. -/
structure ContributionSignature where
  /-- GitHub handle (without leading `@`), verified against `github.actor` in CI. -/
  github : String
  /-- Normalized model identifier, e.g. `"claude-sonnet-4-5"`, `"gpt-5"`, `"gemini-4-carbon"`. -/
  model : String
  /-- Reasoning effort setting used during the session. -/
  reasoningEffort : ReasoningEffort := .unknown
  deriving DecidableEq, Repr, Inhabited

/-- Exact location in a version-pinned arXiv LaTeX source bundle indexed via InspireHEP. -/
structure LaTeXRef where
  /-- InspireHEP texkey, e.g. `"Ai:2022htq"`. -/
  inspireKey : String
  /-- Version-pinned arXiv identifier, e.g. `"2205.15093v3"`. -/
  arxivEprint : String
  /-- Relative `.tex` path inside the extracted e-print archive, e.g. `"main.tex"`. -/
  file : String
  /-- 1-based inclusive start line in `file`. -/
  lineStart : Nat
  /-- 1-based inclusive end line in `file`. -/
  lineEnd : Nat
  /-- Optional LaTeX `\label{...}` anchor if present. -/
  latexLabel : Option String := none
  deriving DecidableEq, Repr, Inhabited

namespace LaTeXRef

/-- Check that line coordinates form a valid non-empty 1-based range. -/
def isValidRange (ref : LaTeXRef) : Bool :=
  0 < ref.lineStart && ref.lineStart ≤ ref.lineEnd

/-- Compact human-readable citation string `InspireKey (file:Lstart-Lend)`. -/
def formatCitation (ref : LaTeXRef) : String :=
  s!"{ref.inspireKey} ({ref.file}:L{ref.lineStart}-L{ref.lineEnd})"

end LaTeXRef

/-- Category of an extracted or formalized literature artifact. -/
inductive ArtifactKind where
  | equation
  | assumption
  | validityLimit
  | definition
  | claim
  | extension
  deriving DecidableEq, Repr, Inhabited

/-- Machine-readable provenance bundle linking a Lean declaration to the literature registry. -/
structure ProvenanceRecord where
  /-- Registry identifier, e.g. `"Ai:2022htq#EQ-01"`. -/
  registryId : String
  /-- Fully qualified Lean declaration name. -/
  leanDecl : String
  /-- Category of item formalized. -/
  kind : ArtifactKind
  /-- Primary LaTeX source coordinate. -/
  source : LaTeXRef
  /-- Registry IDs of physical/mathematical assumptions required (`ASSUMP-*`). -/
  assumptions : List String := []
  /-- Registry IDs of validity regime constraints (`LIMIT-*`). -/
  validityLimits : List String := []
  /-- Signed contributor & AI model metadata. -/
  signedBy : ContributionSignature
  deriving DecidableEq, Repr, Inhabited

end LeanHEP
