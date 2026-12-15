# Brocard–Ramanujan: the factorials one less than a square

**Alex Berish · Azerite Labs** · [ORCID](https://orcid.org/0009-0000-5039-8668)

The question is [Erdős problem 398](https://www.erdosproblems.com/398), also known as Brocard's problem. For which natural numbers is a factorial one less than a square? The two declarations in [Solution.lean](Solution.lean) give the answer in two forms.

- `Brocard.indices` states that the set of `n` with `n!+1=m²` for some `m` is exactly `{4,5,7}`.
- `Brocard.pairs` gives the ordered pairs `(4,5)`, `(5,11)`, `(7,71)`, in both directions.

Both coordinates are natural numbers, including zero. For signed integer square roots one must add the three negative roots. The question concerns a factorial equation, **not** Brocard's conjecture on gaps between prime squares.

This is the Lean 4.35.0 comparison project for the [archived Lean 4.34.1 proof](https://doi.org/10.5281/zenodo.25234335). The [original source and replay log](https://github.com/alex-berish/maths/tree/0e0f23c6a772f68363a1fffc1942779c53d31ef4/brocard-ramanujan) remain available separately.

## Proof

If `m` is odd, put `U = (m+1)/2` and `V = (m-1)/2`. Then `U = V+1` and `4UV = n!`. The useful inputs are **U and −V**: subtracting one interchanges their absolute values. Consequently a prime seen by one estimate in the first argument is seen by the other in the second. A period-twelve weight pays for the small valuations where the local gains are insufficient. Expanding that weight into log-factorials cancels the leading term of the error, giving `n < 49152`. Each smaller index except 4, 5 and 7 has a modular obstruction checked with `decide +kernel`.

See [Derivation.md](Derivation.md) for the mathematics, including the exact local constants and the treatment of 2 and 3.

| Files | Role |
| --- | --- |
| [FiberLocal](Brocard/FiberLocal.lean), [FiberGlobal](Brocard/FiberGlobal.lean) | Check the signed inputs against the local and global comparison hypotheses. |
| [Sharp](Brocard/Sharp.lean), [Weight](Brocard/Weight.lean) | Bound the loss at each prime and sum the periodic allowance using the von Mangoldt function. |
| [Check](Brocard/Check.lean), [Windows](Brocard/Windows.lean) | Prove soundness of the modular certificate and verify all 64 blocks, including the boundary residues. |
| [End](Brocard/End.lean) | Establish the cutoff, the finite classification, and the square roots from the signed bound. |
| [FromSpectral](Brocard/FromSpectral.lean), [Solution](Solution.lean) | Apply the cyclic comparison and supply the proof of the spectral inequality. |

## Relation to earlier work

This is a different proof from the [December 15 preprint](https://doi.org/10.5281/zenodo.25230146). That paper takes a dihedral height comparison as an input; its Lean 4.24.0 file assumes inequality (1), has cutoff ten million, and uses native evaluation. The present development does **not** discharge inequality (1). It bypasses it by proving a signed estimate using the cyclic construction. This does not claim any change to the earlier publication or establish discovery priority.

The input is [OpenAI's Beal development](https://github.com/openai/math/tree/d8a83e95f2784780115951f4e26343f0de305676/lean/OAI/NumberTheory/Beal), in particular `Spectral.inequality`, `Cyclic.global_of_spectral` and `Cyclic.localBridge`. The conclusion of Beal's conjecture is not used. The 806 needed source modules are included under [OAI](OAI/), with [their licence](OAI/LICENSE). No copy of the answer to the challenge or unproved height axiom belongs to the proof chain.

## Lean 4.35.0 comparison package

[Challenge.lean](Challenge.lean) contains just the two statement stubs for Comparator. They have no role in the construction of either proof. [Solution.lean](Solution.lean) imports the real proof modules and **does not** import the challenge. The comparison config is [comparator.json](comparator.json). Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.

The [patch](port-435.patch) shows exactly what changed in the vendored upstream development for Lean / mathlib 4.35.0. The eight Brocard modules and the solution file are unchanged from the original 4.34.1 package. With a local copy of `openai/math`, use `node check-sources.mjs /path/to/openai-math` to compare the changed file list. To recreate the full diff, apply the patch to the pinned checkout under `lean/` and compare the files listed in [upstream-files.txt](upstream-files.txt).

From this directory, with the supplied toolchain and manifest:

```sh
lake exe cache get
lake build Challenge Solution
```

For the sandboxed comparison run, use a compatible Linux environment with bubblewrap and the bundled checkers. See [the registry template](https://github.com/PalomarRegistry/PalomarTemplate/blob/main/scripts/verify-comparator.sh) for the external-kernel configuration. Local stand-alone checks can also be run from this directory with Node.js and a fresh export directory:

```sh
lake env node export.mjs Challenge /path/to/new-export-directory
lake env node export.mjs Solution /path/to/new-export-directory
```

The second command rechecks the exported solution in NanoDa and con-ron. This verifies proof objects independently but is not the full sandboxed statement comparison or a registry verdict.

## Extra checks

These scripts are optional and are not trusted by the proof. They require only Node.js with BigInt support.

```sh
node verify-windows.mjs
node verify-constants.mjs
node witnesses.mjs | diff -u Brocard/Windows.lean -
```

The first reads the actual hexadecimal integers in the Lean file. It checks every modular witness, the factorial residues at all block boundaries and all three positive instances. It independently tests the nonresidue at each excluded index by Euler's criterion and checks primality of all 17 moduli. The second checks the numerical inequalities with integer arithmetic and explicit logarithm bounds. The last regenerates the 64 certificates for comparison. None of these scripts is needed to compile the proof.

## Authors and sources

This proof was developed with OpenAI Codex. The external inputs are Lean, mathlib and the mathematical work credited under `OAI/`. The [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) entry is the source of the question. The [conditional finiteness result](https://github.com/StevenHrovat/abc-consequences-lean/blob/035e0a3b2833e1aa86d45d617278e4f1032af6dc/Challenge.lean) about this equation assumes abc and is not an input. No claim of external peer review or platform approval is made.
