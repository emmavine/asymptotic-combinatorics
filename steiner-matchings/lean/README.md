# Large matchings in Steiner systems of codimension one

Lean 4 proofs for [Emma Vine's article](../article/steiner-matchings.pdf), [doi:10.5281/zenodo.25791386](https://doi.org/10.5281/zenodo.25791386). Start with
[Challenge.lean](Challenge.lean), which imports only Mathlib. Its three `sorry` mark
the statements to be proved. [Solution.lean](Solution.lean) imports the proofs under
the same names, independently of the exercises.

## The results

Fix an integer $d\ge 4$. In a Steiner system $S(d-1,d,n)$ each block has $d$ points
and every set of $d-1$ points is contained in exactly one block. Write $M(D,k)$ for
the number of unordered families of $k$ pairwise disjoint blocks avoiding a given
set $D$. Write $r$ for the size of $D$ and $h=n-r-dk$ for the number of uncovered
points **outside** $D$. The reference count is

$$
\mathcal L(r,k)=\frac{(n-r)_{dk}}{k!\,\bigl(d!\,(n+1-d)\bigr)^k},
$$

where $(a)_b$ is a falling factorial. The denominator uses the original order $n$.

All three proofs are in [SteinerMatchings.Main](SteinerMatchings/Main.lean).
The table gives their names in the namespace `SteinerMatchings`.

| Article | Statement | Lean proof |
|---|---|---|
| Theorem 1.1 | For every fixed $R$, uniformly in the system, $r\le R$ and $k\ge0$ with $h\ge3$, one has $M(D,k)=(1+o(1))\mathcal L(r,k)$. | `three_free` |
| Theorem 1.2 | When $n=dk+2$, one has $\delta_d\mathcal L(0,k)\le M(\varnothing,k)\le(2+o(1))\mathcal L(0,k)$ for some $\delta_d>0$. | `two_free` |
| Corollary 1.3 | In every sufficiently large system a matching has size $\lfloor n/d\rfloor$ if $n\bmod d\ge2$ and size $\lfloor n/d\rfloor-1$ otherwise. | `large_matching` |

The quantifiers in [Statement.lean](SteinerMatchings/Statement.lean) make uniformity
explicit. In Theorem 1.1 the threshold follows the bound $R$ and the tolerance,
and precedes the system, the forbidden set and the matching size. In Theorem 1.2
the positive lower constant precedes the tolerance in the upper bound. The two
uncovered points are unspecified. Corollary 1.3 gives an actual matching. For residues
zero and one it leaves open whether a larger matching exists.

The results assume a system is given. For example, when $3\mid d$, no system with
$n\ge d$ can have $n=dk+2$. Counting blocks through a fixed set of $d-3$ points
would require $\binom{n-d+3}{2}/3$ to be an integer. The formal claims concern the
three results above. They exclude the existence results for designs, historical
comparisons, an explicit value of the lower constant and sharpness of the factor two.

## Following the proof

The package contains 154 modules in [SteinerMatchings](SteinerMatchings) and
the 117 [NearTransversals](NearTransversals) modules required by their imports.
All supporting files are included.

1. [Exact extraction](SteinerMatchings/Design/Conclusion.lean) expresses the count as
   a normalized pairing. The [contour argument](SteinerMatchings/Localization/Integral.lean)
   and [local estimates](SteinerMatchings/Local/Conclusion.lean) control its contributions.
2. To [bound the projected words](SteinerMatchings/Reading/Conclusion.lean), Lean first
   inserts the forbidden letters. It uses a [finite moment functional](NearTransversals/Moments.lean)
   defined by falling factorials. The article works on the reduced test with an inverse
   gamma variable. Lean also [reads the exceptional letters recursively](SteinerMatchings/Diagonal/Recursion.lean).
3. When exactly two points remain, the [saturation estimate](SteinerMatchings/Saturation/Conclusion.lean)
   and the [sign argument](SteinerMatchings/Signs/Conclusion.lean) prevent cancellation
   from destroying the lower bound.

## Reproducing the checks

Use a standalone copy of this folder with [elan](https://github.com/leanprover/elan),
Git and Bash 4 or newer. The toolchain and manifest pin Lean 4.36.0 and Mathlib v4.36.0.
Run the following commands in this folder. On Windows, use Git Bash.

```bash
lake exe cache get
bash check.sh
```

Allow a few hours for a first build. The last line should be `== All checks passed`.

- [check.sh](check.sh) scans the proof sources and builds both interfaces and the
  libraries. Use `bash check.sh --sources-only` for just the source scan.
- [CompareStatement.lean](scripts/CompareStatement.lean) compares the ten definitions,
  the auxiliary proof generated for a numeral and all three theorem statements.
- [PrintAxioms.lean](scripts/PrintAxioms.lean) checks the three results and eleven
  intermediate theorems. The only permitted axioms are `propext`, `Classical.choice`
  and `Quot.sound`. It inspects all compiled project declarations, including private
  bodies. Lean generates an unsafe helper to read the constructor tag of
  `NearTransversals.Kind`. The script verifies its name, defining module and body.
  For `SteinerMatchings.Diagonal.bound` the kernel uses structural recursion on
  natural numbers. Lean also emits a partial helper for execution. The script checks
  its type and recursion argument and rejects any reference to that helper from
  another project declaration.

After a build, `bash scripts/kernel_check.sh` replays the proofs with `leanchecker`.
Use `--list` to see the modules or `--targets` to see the corresponding invocations.
Lean 4.36.0 treats a target as a module prefix. The script groups each of `Diagonal`,
`Reading`, `Scalar` and `Series` with its descendants and checks the replay inventory.
The four selections `--part 1/4` through `--part 4/4` cover all 271 library modules
and `Solution` exactly once.

## Scope of the review

A separate session of Astra 6.3 audited the formal statements and found them
faithful. Another session of the same model reviewed the manuscript. Local checks
compared the compiled statements and definitions and checked the axioms. Unchanged
library sources used the corresponding compiled objects from the audited development.
The public workflow of this repository makes a clean build and compares the statements and the axioms at each change. [comparator.json](comparator.json) lists the targets and
[formalization.yaml](formalization.yaml) records the scope and review status.

## Use of artificial intelligence

The author directed the project and selected the questions and results.
Astra 6.3, used through Codex, developed the original mathematical arguments. Astra 6.3 also
developed the final proofs, wrote the Lean formalization and the manuscript, and checked references.
Separate sessions of the same model were used for mathematical review and for the audit of the
formal statements. Claude Opus 5.6 (Anthropic) was used for a further literature search, a last
check of the formal statements and small edits of the text.
No human expert has reviewed the proofs.

## License

See the [Apache License 2.0](LICENSE) and [NOTICE](NOTICE) for the origin of the code.
