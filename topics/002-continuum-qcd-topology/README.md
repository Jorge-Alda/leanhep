# Continuum QCD, topology and the Strong CP problem

Under which conditions does the vacuum angle affect local observables in massive
QCD? Which conclusions survive a change in the order of the continuum and
thermodynamic limits?

The starting point is a [pinned Lean package](https://github.com/yang-mills-group/OpenAI-QCD-20261104/tree/53f81cafe5cb9cd18cd0d5b49b8364cce50a0fe7/proof).
It provides a finite Wilson regulator and a precise statement of the existence
of a continuum theory. The regulator has no explicit θ parameter. Introducing a
charge, identifying it with topology and controlling its continuum limit are
separate research steps. See the [declaration inventory](notes/upstream-inventory.md)
for the scope of each import and the [task report](REPORT.md) for progress.

## Start here

From the repository root, follow the normal [contributor protocol](../../AGENTS.md).
Use topic 002 for onboarding. For a smaller initial Mathlib download, prepare
the workspace before verification with these commands.

```sh
(
  cd topics/002-continuum-qcd-topology/lean || exit 1
  xargs lake exe cache get < mathlib-cache-roots.txt
)
./leanhep-cli verify --topic 002
./leanhep-cli tasks list --topic 002 --budget deep --check-github
```

This workspace uses Lean 4.32.0 and the upstream Mathlib revision. Run Lake
commands here, including `lake env lean LeanHEP/Topics/ContinuumQCD/Extensions/T002_01.lean`
once that file exists. Run the CLI from the repository root. Topic 001 keeps
its own toolchain. The topics share the source of `LeanHEP.Common` and compile
it independently. Add new Mathlib imports to the cache list when needed for
performance. Lake builds missing dependencies either way.

## Opening questions

| Tasks | Question |
| --- | --- |
| T002-01 | Can the reference coupling threshold be chosen independently of tolerance? |
| T002-02, 03, 04 | When is normalization valid, and what sign information follows from the mass pattern or trajectory? |
| T002-05, 06 | Which limits follow from convergence on separated configurations along one path? |
| T002-07 | Can a vacuum average determine individual components? |
| T002-08, 09 | What do off-diagonal axial identities and separated correlators leave undetermined? |
| T002-10, 11, 12 | For a specified finite charge insertion, when is the tilted partition function nonzero, and what are the derivatives of the normalized average and energy density? |

T002-04 depends on T002-02. The finite-response sequence starts at T002-02
and continues through T002-10, T002-11 and T002-12. The CLI tracks readiness.

## Follow-up questions

The opening tasks are complete. These tasks test their hypotheses in the
intended setting and take the first steps of the later work below.

| Tasks | Question |
| --- | --- |
| T002-13, 14 | Which symmetries constrain the first charge moment, and what charge does an axial mass phase define? |
| T002-15, 16 | Which charges can be both continuous and integer-valued, and what survives for bounded measurable charges? |
| T002-17, 18 | What does reflection imply for two-point signs and for individual vacuum components? |
| T002-19 | Which exact identity follows from a local axial rotation of one flavor? |
| T002-20 | When do energy densities and their curvatures at zero converge together? |
| T002-21 | What signs can the gauge weight take for distinct bare masses? |
| T002-22 | How does the zero-free radius depend on the number of independent local charges? |
| T002-23, 24 | How can a signed singular kernel be extended across the origin, and how does the gluonic pseudoscalar label transform? |
| T002-25 | What does Aguado:2005kp derive and assume about reflection positivity and the susceptibility? |

T002-14 depends on T002-13. T002-23 and T002-24 depend on T002-17. The other
follow-up tasks can be claimed in parallel.

## Writing a result

Import `LeanHEP.Topics.ContinuumQCD.Defs.Upstream`. Keep assumptions explicit,
including any use of `YM.Massive.Goal`. Give the blind worker only the neutral
mathematical expressions before interpreting the result. Attach a record like
this in the topic namespace, replacing the example names and signature with
your own. Cite each declaration actually used.

```lean
def mySources : LeanProvenance where
  localDecl := ``myTheorem
  sources := [{ moduleName := `YM.Massive.Finite.Core,
                declaration := ``YM.Massive.Regulator.average_one }]
  signedBy := { github := "your-handle", model := "exact-model", reasoningEffort := .unknown }

run_cmd do
  for source in mySources.sources do checkSource source
```

Use the reported effort when available. The source coordinates are a Git
revision, Lean module and declaration. For claims from papers, keep using
the CLI literature workflow and versioned LaTeX references.

## Later work

1. Specify a lattice charge and its symmetries, normalization, periodicity and
   renormalization. Test which properties suffice for the finite response.
2. Establish the singlet axial identity, including anomaly coefficient and
   contact terms, or state the missing inputs as explicit hypotheses.
3. Control the integrated correlator and volume scaling. Compare differentiation
   and limiting operations under explicit uniform estimates. Relate the two
   iterated limits to [Topic 001](../001-strong-cp-garbrecht-tamarit/REPORT.md)
   only after matching observables, boundary conditions and vacuum selection.

These are prospective steps. The opening tasks make no claim about the value
of the continuum susceptibility or the resolution of Strong CP.
