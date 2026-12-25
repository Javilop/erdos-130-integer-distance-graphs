# Integer distances in general position with small independent sets and long cycles

[Article (PDF)](paper.pdf) · [LaTeX](paper.tex) · [Public verification](https://github.com/Javilop/erdos-130-integer-distance-graphs/actions) · [Erdős #130](https://www.erdosproblems.com/130)

**Javi Lopez, 22 December 2026. A partial result.** Join two distinct points if and only if their distance is a positive integer. No three points may be collinear and no four may lie on a circle.

For every sufficiently large $n$, put $u=\log n$ and $v=\log\log n$. The paper gives three constructions on $n$ points.

| Restriction | Guaranteed chromatic number, up to constants |
|---|---|
| No four pairwise adjacent points | $u^{4/5}/v^2$ |
| Girth at least a constant times $(u/v)^{1/3}$ | $u^{2/3}/v^{8/3}$ |
| Girth at least a constant times $\sqrt u$ | $\sqrt u/v$ |

The first two improve the dependence on the number of points in [Tomon, Theorem 1.6](https://arxiv.org/abs/2610.03517v2). Here we have no coordinate bound. Theorem 2 gives exponential size in the girth for a fixed chromatic threshold.

The [guide to Theorem 1(i)](REVIEW.md) states the specialization lemma and the comparison theorem, explains the arithmetic step for the squared lengths and compares all three rates.

A [separate verification guide](VERIFICATION-GUIDE-efft9h.md) checks Theorems 1(ii)–(iii), 2 and 9, with Lemmas 6–8, step by step and matches the Lean statements to Lemma 6.

The proof uses words with prescribed letter multiplicities. Proposition 1 gives **faithful** realization of every induced four-clique-free subgraph of their transposition graph, combining the [Open Math Agents additive construction](https://github.com/lefttosolve2/open-math-agents/pull/30865) with [Lloyd.H’s specialization method](https://github.com/cat-stack-boop/erdos-130-lean/tree/6c2ef710974315eda33abe4e34c7b4ed04268b2a/paper).

Theorem 9 describes the joint chromatic and clique spectrum in terms of the finite integral clique parameter from [#213](https://www.erdosproblems.com/213). It also gives sharp diameter bounds under finite deletions. The exact numerical clique maximum is outside this result. The qualitative infinite chromatic conclusion is due to earlier work, credited in the paper.

## How to verify

The proof is in the article. The Lean project covers specific implications. See [Transfer.lean](formal/Transfer.lean) for the proofs and [Audit.lean](formal/Audit.lean) for their interfaces. The main formal lemma `Audit.three_hits` starts with actual squared distances. It shows that only the foci can admit one fixed distance offset at three distinct parameters. The other formal checks include the degree estimate from line incidences and a profile size inequality. The probabilistic proof, algebraic realization and infinite construction are written arguments.

From the repository root, with Python 3.10+, Poppler and either Tectonic or a standard TeX Live installation, run

```sh
sha256sum --check SHA256SUMS
python3 -B checks/distance.py
bash checks/build.sh
```

On macOS use `shasum -a 256 -c SHA256SUMS`. The finite checks include all 1,048,576 induced vertex sets of J(6,3), the 271 independent sets, line and clique checks on four word profiles, all four-cliques and overlapping pairs in the middle layers of ranks three through five, closed walk counts through length eight for ranks one through five, 67,925 geometric parameter tuples and 17,760 path cases.

With Lean and Mathlib v4.36.0, using elan for the pinned Lean version, run

```sh
cd formal
lake exe cache get $(awk '$1 == "public" && $2 == "import" && $3 ~ /^Mathlib\./ {print $3}' *.lean | sort -u)
lake build
bash ci/check.sh
```

The check requires eight axiom reports, rejects eight altered interfaces and runs a fresh kernel replay including imports. Public logs are attached to the Actions run.

Code is under [MIT](LICENSE). The manuscript, explanatory notes and applicable data are under [CC BY 4.0](LICENSE-DATA). OpenAI Codex (GPT-6) assisted extensively in research, proofs, checks, software and writing. Anthropic Claude also assisted in reviewing the clique literature and the connection with #213.
