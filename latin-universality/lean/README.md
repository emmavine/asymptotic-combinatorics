# Universality of block counts in Latin squares

[Paper](../article/latin-universality.pdf) · [Statements](Challenge.lean) · [Proof entry point](Solution.lean) · [Checks](check.sh)

Emma Vine

Fix a Latin square of order $n$. Choose independent uniform partitions
of its rows, columns and symbols into labelled classes of given sizes.
For each triple of classes record the number of cells meeting the three
restrictions. The observer sees the whole table, but the partitions
themselves are forgotten.

If every class has size at least $n^{39/40}$, then the laws of the
tables from any two Latin squares of the same order, with the same
class sizes, are within $O(n^{-21/160})$ in total variation. The constant
is absolute. Each axis may have its own list of sizes.

## Reading the statements

Open [Challenge.lean](Challenge.lean) in the namespace `LatinBlocks`.
`Colour i` has $i+1$ colours. The omitted reference colour is `none`.
The $ijk$ blocks avoiding the three reference colours determine the
full table by its two-dimensional margins. `Valid` requires at least
two classes on the axis, the prescribed total, and the lower bound on
all proportions. The degenerate case is stated separately. We write
`scale n` for $n^{1/160}$.

| Paper | Formal results |
| --- | --- |
| Theorem 1.1 | `latin_bound`, `equal_blocks`, `degenerate` |
| Theorem 1.2 and the case of two classes | `latin_balanced`, `number_eq`, `halves`, `witnesses` |
| Theorem 2.1 | `positive_definite`, `lattice_local` |
| Theorem 2.2 | `comparison`, `variation`, `same_lattice` |
| Proposition 2.3 | `mean_free`, `covariance_delta` |
| Corollary 3.1 and counting identities | `simple_bound`, `balanced`, `enumeration`, `simple_exists`, `det_axis`, `assignments_card`, `triples_card`, `balanced_card` |
| Corollary 3.2 | `families`, `orthogonal` |
| Sections 3.3 and 3.4 | `encodings`, `orthogonal_array`, `steiner`, `one_factorization`, `plane_section`, `obstruction` |
| Theorem 10.1 | `residue_boxes`, `joint_threshold` |
| Proposition 10.2 and scalar consequences | `residue_profile`, `residue_transition`, `residue_threshold` |

For the local theorem, the marks are integer vectors of fixed dimension.
Each line has the same vector sum and the sum of the absolute values on
each line is bounded. The marks occurring at least $\delta n^2$ times
generate a full-rank lattice $\Gamma$ containing every mark. Central
points in $\Gamma^{ijk}$ have positive mass with a relative Gaussian
estimate. For a common line sum and Gram matrix let $J$ be the larger
index of $\Gamma_1\cap\Gamma_2$ in the two lattices. The two distributions
then satisfy

$$
1-d_{\mathrm{TV}}=J^{-ijk}\left(1+O(n^{-21/160})\right).
$$

The formal proof of `variation` constructs an event of the complete
table attaining the distance. The relative error applies to the
overlap even when the overlap tends to zero.

For $q$ equal classes in the Latin square case, `latin_balanced`
requires $q\ge2$, $n=qm$, $q^{40}\le n$ and $n^2=q^3x$.
The target $x$ is the count in each of the $q^3$ blocks.
The multiplier turning the probability into an exact count is
$(n!/(m!)^q)^3$. The finite covariance correction is smaller than the
relative error.

The congruence theorems use fixed dimensions and proportions bounded
away from zero. The free counts are asymptotically uniform jointly in
relative error precisely when the maximum modulus is $o(n)$. The
Fourier profile is a separate estimate for a single count.

## Proof structure and limits

[BlockLaws.Main](BlockLaws/Main.lean) collects the results.
[Core](BlockLaws/Core.lean) combines the central expansion, the bounds
outside the ellipsoid, and Fourier inversion in the original frequency
cube. The directory `Comparison/Lattice/Intrinsic` removes the choice
of a basis and treats unequal lattices. `Balance` and `Enumeration`
give exact counts and asymptotic estimates. `Examples` uses one set of
three partitions for a family of squares. `Residues`, `Boxes` and
`JointResidues` prove the congruence results.

The bounds leave open the range $q^3=o(n)$. There is no general claim
for marks outside the lattice of the frequent entries, or for using a
single partition in all three roles. For a Steiner triple system, all
six orders and the diagonal are included. For a one-factorization, the
edges to the removed vertex give the diagonal. The orthogonal array
encoding uses three columns of strength two and index one. Hypercubes
are used through two-dimensional sections. The background discussion
of weak convergence, equation (1.2) and the one-set observation about
Steiner triples are outside the formalization.

## Reproducing the checks

Use a standalone copy with Bash, Python 3.10 or later and Lean's Elan
toolchain manager. [lean-toolchain](lean-toolchain) selects Lean 4.36.0.
The [Lake manifest](lake-manifest.json) pins Mathlib v4.36.0 at
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` and fixes its dependencies.
From this directory run

```sh
lake exe cache get
bash check.sh
```

Allow one to two hours on a small machine with the Mathlib cache.
This is a planning estimate. Local checks reused compiled proof modules.

1. [Scan the sources](scripts/check_sources.py) and follow imports from
   `Solution`. All 217 modules must be reachable. Only the separate
   statements in `Challenge` contain the 35 deliberate `sorry` placeholders.
2. Build the library and the two entry points separately. `Challenge`
   imports only Mathlib. The proofs do not import `Challenge`.
3. [Compare the compiled declarations](scripts/CompareStatement.lean).
   The 35 theorem types, 117 definitions and six generated auxiliary
   proofs must agree.
4. [Check declarations and axioms](scripts/PrintAxioms.lean), including
   private declarations. Repeated equation or simplification lemmas
   must have identical types. Every proof term contributes its own
   dependencies to the check. The 35 results use exactly `propext`,
   `Classical.choice` and `Quot.sound`.

After building, `bash scripts/kernel_check.sh` requests a separate
kernel replay of the library and `Solution`, one module at a time.
Use `bash scripts/kernel_check.sh --part 1/3` for the first of three
parts and similarly for the others. [comparator.json](comparator.json)
lists the 35 statements. [formalization.yaml](formalization.yaml)
records the scope and provenance.

## Authorship and review

The author directed the project. Astra 6.3, used through Codex,
developed the original arguments for Latin squares. It was
also used to develop the proof by conditioning,
extend the results to vector arrays and different lattices, write the
manuscript and Lean proofs, and check references. Separate AI sessions
reviewed the arguments and manuscript and audited the formal statements.
Claude Opus 5.6 was used for a last literature
search, a last check of the formal statements and small edits. No human expert has reviewed the proofs.

## License

The Lean sources and verification tools are licensed under
[Apache 2.0](LICENSE). See [NOTICE](NOTICE) for provenance.
