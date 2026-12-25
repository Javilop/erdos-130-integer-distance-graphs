# Integer-distance graphs: checking Theorems 1(ii)–(iii), 2 and 9

Repository `Javilop/erdos-130-integer-distance-graphs`.
- **Reviewed commit:** `0141b44f6d344eb4f089bf3215be5785f2b5130f` (22 Dec, run 51150761744).
- **Current head:** `d610a638643e3af6a92e58d71a5d33f7ea065ca4` (24 Dec). It adds only [REVIEW.md](REVIEW.md), the guide to the two inputs of Theorem 1(i).
- `paper.tex` is byte-identical at both commits (SHA-256 `273dcdec…8d5525`), so the line numbers below refer to either. Links such as [l.264–282](paper.tex#L264-L282) open the lines.
- EPAD row [efft9h](https://erdosproblemaday.com/submission/efft9h). We fetched the page on 25 December 2026.

**What the review left open.** The update of 24 December 2026 accepts Theorem 1(i) in full. It ends:

> "Theorems 1(ii)–(iii), 2 and 9 were not re-read, so the verdict stays PARTIAL."

This guide covers exactly those parts: Theorem 1(ii)–(iii), Theorem 2, and Theorem 9 with its Lemmas 6–8. Each step comes with the reason it holds and, where possible, an independent check.

**Summary:**
- **No false step and no missing argument** in Theorem 1(ii)–(iii), Theorem 2, Lemmas 6–8 or Theorem 9.
- **Three implicit conditions** each deserve one sentence (G1–G3 in §8). All are covered by "sufficiently large" or "sufficiently small" in the text. None changes a statement.
- **Lean already covers the algebra of Lemma 6:**
  - `three_hits` is the two-neighbour case, derived directly from the squared-distance equations;
  - `affine_hits` is the line exclusion;
  - `scale_foci`, `extra_distance`, `eliminate` and `zero_coeffs` are the intermediate identities.
  - Lemma 6 is the only nontrivial algebra in the geometric part of Theorem 9.
- **Reading time:** about 35 minutes along the route in §9.

## 1. What each part uses

| Part | New ingredients | Ingredients already accepted on 23–24 Dec |
|---|---|---|
| Theorem 1(ii)–(iii), [l.284–372](paper.tex#L284-L372) | Lemma 5 (cycle counts, [l.264–282](paper.tex#L264-L282)); deletion of short cycles; the tail estimate for (iii); the substitution | The lines and cliques of §2 ([l.108–132](paper.tex#L108-L132)); Proposition 1; Lemma 3 (containers) and Lemma 4 (tails); the extraction and "all sizes" steps ([l.340–363](paper.tex#L340-L363)) |
| Theorem 2, statement [l.84–94](paper.tex#L84-L94), proof [l.375–392](paper.tex#L375-L392) | Lemma 5 with p = a/d² | Lemmas 3–4, Proposition 1 |
| Theorem 9, [l.498–587](paper.tex#L498-L587) | Lemmas 6–8 ([l.405–484](paper.tex#L405-L484)); the round-by-round construction | Theorem 2, used only to supply finite blocks of a given chromatic number and girth |

Parts (ii) and (iii) run the same machine as part (i), with different parameters and a different deletion. The steps that are new to them are Lemma 5, the cycle deletion and the (iii) tail.

## 2. What Lean covers

`formal/Audit.lean` restates eight results from `formal/Transfer.lean`. CI checks the axioms, rejects altered statements and runs a fresh replay. The six results that matter here all concern Lemma 6:

| Lean interface | Paper | Content |
|---|---|---|
| `scale_foci` | [l.420–424](paper.tex#L420-L424) | distances m and m+1 to (0,0) and (L,0) give 2Lx = L²−1−2m and (2Ly)² = R(m) |
| `extra_distance` | [l.437–444](paper.tex#L437-L444) | a third distance m+k to (c,d) gives d·(2Ly) = A + Bm, with the paper's A and B |
| `eliminate` | [l.427–431](paper.tex#L427-L431) | the expansion of (A+Bm)² − d²R(m) as a quadratic in m |
| `zero_coeffs` | [l.428–431](paper.tex#L428-L431) | a quadratic with three distinct roots is zero ("quadratic interpolation") |
| `affine_hits` | [l.427–435](paper.tex#L427-L435) | three parameters on one relation dY = A + Bm force d = A = B = 0, when L > 1 |
| `three_hits` | [l.437–447](paper.tex#L437-L447) | three parameters at the same offset k from (c,d) force d = 0 and (c,k) ∈ {(0,0), (L,1)}: only the two prescribed points |

The other two, `profile_size` and `incidence`, are the degree deduction in Lemma 3 (Theorem 1(i), already accepted). Everything else in this guide is written mathematics: the probability, Lemma 5, Lemmas 7–8 and the construction of Theorem 9.

## 3. Theorem 1(ii)–(iii), step by step

Notation from §2 of the paper: words of length d = qm with m copies of each of q letters, N words, λ = d(q−1) lines through each word, sampling probability p, μ = pN.

| Lines | Step | Why it holds |
|---|---|---|
| [120–132](paper.tex#L120-L132) | Each word lies on λ lines, each edge on exactly 2, and every clique of size ≥ 3 lies in a line | Subtract a fixed member x. The differences have pair supports with opposite coefficients, and any two meet with equal coefficients. Three pairwise-meeting pairs with no common point would force the coefficient sign to alternate around a triangle, which is impossible. So all supports share one coordinate and one target letter. Lemma 5 and every clique count rest on this. |
| [275–278](paper.tex#L275-L278) | A closed walk of ℓ transpositions touches at most ℓ coordinates. Walks ≤ N·C(d,ℓ)·ℓ^{2ℓ} ≤ N(edℓ)^ℓ | A transposition swaps two different letters, so a coordinate touched exactly once ends with a different letter and the walk cannot close. The ℓ steps make 2ℓ touches, and each touched coordinate is touched at least twice, so at most ℓ coordinates are touched. Choose a superset of ℓ coordinates (C(d,ℓ) ways); each step picks an ordered pair in it (≤ ℓ² ways). C(d,ℓ) ≤ (ed/ℓ)^ℓ gives the bound. It needs ℓ ≤ d, which the lemma assumes. |
| [266–270, 279–280](paper.tex#L266-L280) | E X_ℓ/μ ≤ b_ℓ = p^{−1}(eℓdp)^ℓ, and b_{ℓ+1}/b_ℓ ≤ e²(ℓ+1)dp | A cycle has ℓ distinct vertices, each kept with probability p: E X_ℓ ≤ N(edℓ)^ℓ p^ℓ = μ·b_ℓ. The ratio is exactly e(ℓ+1)dp·(1+1/ℓ)^ℓ, and (1+1/ℓ)^ℓ ≤ e. |
| [272, 280–281](paper.tex#L272-L281) | E X_3/μ ≤ d²mp² | A triangle is a clique, so it lies in a line, and that line is unique (the shared coordinate and target letter determine it). A line has m+1 words, so a word lies on at most λ·C(m,2) ≤ d²m/2 triangles. Hence E X_3 ≤ (N·d²m/2)·p³ ≤ μ·d²mp². Brute force confirms the counts (§7). |
| [294–297](paper.tex#L294-L297) | Profiles: (ii) m = q², p = cd^{−4/3}; (iii) q = 2, m = d/2, p = cd^{−3/2} | Both have the form p = cd^{−1−γ}, with γ = 1/3 and 1/2. |
| [306–308](paper.tex#L306-L308) | Triangle cost ≤ μc²·m·d^{−2γ} ≤ μc² | μ·d²m·p² = μc²·m·d^{−2γ}. In (ii) m·d^{−2/3} = q²/q² = 1. In (iii) m·d^{−1} = 1/2. |
| [309–316](paper.tex#L309-L316) | Σ_{ℓ=4}^{⌊d^γ⌋} E X_ℓ ≤ 2μb_4 = 2(4e)⁴μc³d^{1−3γ} | For ℓ+1 ≤ d^γ the ratio is e²(ℓ+1)·c·d^{−γ} ≤ e²c ≤ 1/2, so the sum is at most twice its first term. Also b_4 = p^{−1}(4edp)⁴ = (4e)⁴c³d^{1−3γ} exactly, and d^{1−3γ} ≤ 1. Lemma 5 needs ℓ ≤ d, which holds because ℓ ≤ d^γ. |
| [316](paper.tex#L316) | Expected cost ≤ μ/32 | The total is at most μ(c² + 2(4e)⁴c³). This is ≤ μ/32 exactly when c ≤ 0.01037. Then e²c ≤ 0.077 ≤ 1/2, so the ratio condition also holds. In (i) the K₄ cost μc³ ≤ μ/32 needs only c ≤ 0.315. "A sufficiently small absolute constant c" ([l.286](paper.tex#L286)) covers both. See G2. |
| [296–297](paper.tex#L296-L297) | Delete one vertex from each cycle of length ≤ ⌊d^γ⌋ | A cycle of an induced subgraph of J[W] is a cycle of J[W]. So after deletion the girth is ≥ ⌊d^γ⌋+1 ≥ 4, the graph is triangle-free and hence K₄-free. That is what Proposition 1 needs ([l.344–345](paper.tex#L344-L345)). |
| [319–322](paper.tex#L319-L322) | η = 2/(m+1); L ≤ 9N log d/d² = o(μ); first factor of Lemma 4 ≤ e^{27A}, A = N(log d)²/d² | log(1/η) ≤ log d because m+1 ≤ d. So L = 1 + (8N/d²)log((m+1)/2) ≤ 9N log d/d². Also L ≥ N/d², because 8 log(3/2) > 1 when m ≥ 2. Then L·log(eμ/L) ≤ (9N log d/d²)·log(ed²) ≤ 27A. And log d/d² = o(p) in all profiles, so L = o(μ) and Lemma 4's condition L ≤ μ holds. |
| [323–334](paper.tex#L323-L334) | (ii): t = 100(A + μ/m); α(J[W])/μ ≪ (log d)²/(pd²) + 1/m ≪ (log d)²/d^{2/3} | t ≥ 100μ/m ≥ ημ, as Lemma 4 requires. The second factor is (eημ/t)^t ≤ (2e/100)^t, so the exponent is ≤ 27A − 2.9·t ≤ 27A − 290A → −∞. Hence α ≤ L + t ≤ 101A + 100μ/m with probability → 1. In (ii), (log d)²/(pd²) = (log d)²/(c·d^{2/3}) and 1/m = d^{−2/3}. |
| [335–338](paper.tex#L335-L338) | (iii): t = 100N log d/d²; log(eημ/t) = −(1/2+o(1))log d; α/μ ≪ log d/√d | ημ = (2/(d/2+1))·c·d^{−3/2}N ≍ 4cN·d^{−5/2}, so t/(ημ) ≍ 25√d·log d/c → ∞. In particular t ≥ ημ (G3). Then log(eημ/t) = −½log d − log log d + O(1), so the exponent is ≤ 27A − (50+o(1))A → −∞. And α ≤ L + t ≤ 109N log d/d², which gives α/μ ≤ 109 log d/(c√d). |
| [341–345](paper.tex#L341-L345) | Extraction: keep B = ⌊μ/2⌋ survivors | \|W\| ≥ 3μ/4 with probability → 1 (binomial, μ → ∞). Markov gives P(deletions > μ/8) ≤ 1/4. With positive probability all three events hold, leaving ≥ 5μ/8 ≥ μ/2 vertices. Passing to an induced subgraph does not increase α and does not decrease the girth. |
| [349–363](paper.tex#L349-L363) | All sizes: log B ∼ d log q; take the parameter just before the first with B > n; ⌈n/B⌉ disjoint copies | Stirling gives log N = d log q + O(q log(m+1)), and \|log p\| = O(log d), so log B ∼ d log q. Consecutive parameters have log-ratio → 1: in (iii) the parameter is m and d = 2m. By minimality, B ≤ n at the previous parameter; B need not be monotone (T1). The copies are placed by Lemma 7. α adds over components: α_total ≤ (n/B+1)α_B ≤ 2(n/B)α_B. |
| [365–371](paper.tex#L365-L371) | Substitution | (ii): u ≍ d log q with d = q³, so d ≍ u/v and log d ≍ v. Then α/n ≪ v²/(u/v)^{2/3} = v^{8/3}/u^{2/3}, and the girth exceeds ⌊d^{1/3}⌋ ≍ (u/v)^{1/3}. (iii): q = 2, so d ≍ u, α/n ≪ v/√u, and the girth is ≫ √u. These are the bounds in Theorem 1. |

**Remark (not an error).** In (iii), L/μ ≍ log d/(c√d) tends to zero slowly. With c = 1/100 the condition L ≤ μ holds only for very large d. The theorem is asymptotic ("for every sufficiently large n"), so this does not matter.

## 4. Theorem 2, step by step ([l.375–392](paper.tex#L375-L392))

| Lines | Step | Why it holds |
|---|---|---|
| [376–378](paper.tex#L376-L378) | q = 2, η = 1/(64k), p = a/d², t = μ/(4k); L/μ → 8 log(64k)/a | L = 1 + (8N/d²)log(64k) and μ = aN/d². N/d² → ∞, so the "1" is negligible. |
| — | Lemma 3 needs η ≥ 2/(m+1) | With m = d/2 this means d ≥ 256k − 2. "d sufficiently large in terms of k" ([l.385–386](paper.tex#L385-L386)) covers it, but the paper does not say so (G1). |
| [378–384](paper.tex#L378-L384) | L ≤ μ/(4k), and the exponent (L/μ)log(eμ/L) + (1/(4k))log(e/16) < 0 with a fixed margin; so α ≤ μ/(2k) | t = μ/(4k) ≥ ημ = μ/(64k), so Lemma 4 applies. Its log-bound is μ times the bracket. Since x·log(e/x) → 0 as x → 0 and log(e/16) = −1.77 < 0, a large a makes the bracket negative. μ → ∞, so the probability → 0. Then α ≤ L + t ≤ μ/(2k). |
| [385–387](paper.tex#L385-L387) | Σ_{ℓ=3}^{g−1} b_ℓ ≤ 2b_3 = O(a²/d) when d ≥ 2e²ag | The ratio e²(ℓ+1)dp = e²(ℓ+1)a/d ≤ e²ga/d ≤ 1/2. Then b_3 = (d²/a)(3ea/d)³ = 27e³a²/d. Lemma 5 needs ℓ ≤ d, which holds since g−1 < 2e²ag ≤ d. |
| [388–389](paper.tex#L388-L389) | Delete ≤ μ/8 vertices to kill all cycles of length 3..g−1 | E[cycles] ≤ μ·54e³a²/d ≤ μ/32 once d is large in terms of k (a depends only on k). Markov, as in Theorem 1. |
| [390–391](paper.tex#L390-L391) | χ > k, girth ≥ g, at most 2^d points, d = O_k(g) | At least 5μ/8 > μ/2 ≥ k·α vertices remain, so χ ≥ n/α > k. The graph is triangle-free, so Proposition 1 applies. N = C(d,d/2) < 2^d. |
| [89–94](paper.tex#L89-L94) | Remark: exponential in g in both directions for k ≥ 3 | A vertex-minimal induced subgraph with χ > k has minimum degree ≥ k. The girth makes nonbacktracking paths of length ≤ ⌊(g−1)/2⌋ from a root end at distinct vertices, which gives ≥ (k−1)^{⌊(g−1)/2⌋} vertices. |

## 5. Lemmas 6–8 ([l.402–484](paper.tex#L402-L484))

Throughout, all pairwise distances are kept above a fixed H > 1 ([l.403](paper.tex#L403)).

**Lemma 6 (a new point with exactly the prescribed integer-distance neighbours, at most two of them).**

| Lines | Case | Why it holds |
|---|---|---|
| [412–413](paper.tex#L412-L413) | No prescribed neighbour | Forbidden sets: lines through two old points, circles through three, and circles of integer radius about old points. These are countably many curves, so a point outside all of them exists arbitrarily far away. Far away also keeps distances above H (T2). |
| [413–416](paper.tex#L413-L416) | One prescribed neighbour O | Take a circle about O of large integer radius r, larger than the radii of the finitely many circles through old triples, so it is none of them. Every other forbidden line or circle meets it in at most two points. Integer distance s to another old point Q forces s ∈ [r−\|OQ\|, r+\|OQ\|], so only finitely many circles about Q matter. The circle is uncountable. |
| [418–424](paper.tex#L418-L424) | Two prescribed neighbours at (0,0) and (L,0), L > H > 1: the point at distances m, m+1 | 2Lx = L²−1−2m and Y² = R(m) = 4L²m² − (L²−1−2m)², with Y = 2Ly. The leading coefficient of R is 4(L²−1) > 0, so R(m) > 0 for large m and the points escape every bounded set. That handles the circles through old triples and the separation. (Lean: `scale_foci`.) |
| [427–435](paper.tex#L427-L435) | Each fixed line excludes at most two parameters | Substituting x = (L²−1−2m)/(2L) and y = Y/(2L) into a line αx + βy = γ gives dY = A + Bm with d = β and B = 2α, so (d,B) ≠ (0,0). Suppose it holds at three parameters. If d = 0, then B ≠ 0 and there is at most one root. If d ≠ 0, then (A+Bm)² − d²R(m) is a quadratic with three roots, hence zero. At m = 0 it equals A² + d²(L²−1)², so A = d = 0 and then B = 0. (Lean: `eliminate`, `zero_coeffs`, `affine_hits`.) |
| [437–447](paper.tex#L437-L447) | Another old point (c,d) excludes only finitely many parameters | An integer distance m+k has \|k\| ≤ \|(c,d)\| by the triangle inequality, so only finitely many k occur. Subtracting squares gives dY = [(c²+d²−k²)L − c(L²−1)] + 2(c−kL)m. Three hits force d = A = B = 0, hence c = kL and A = k(k−1)L(L²−1) = 0, so k ∈ {0,1}. That is one of the two prescribed points. (Lean: `extra_distance`, `three_hits`.) |

Notation: in this proof "d" is the old point's y-coordinate and the coefficient in dY = A + Bm. That is consistent, but it clashes with the word length d of §2 (T3).

**Lemma 7 (a finite realized block added far away, disjoint and induced), [l.449–468](paper.tex#L449-L468).**
- **Dilation by an integer k ≡ 1 modulo every denominator.** If a rational length a/b is not an integer, then ka/b ≡ a/b mod 1, so it stays non-integral. Integer lengths stay integers and irrational ones stay irrational. A large k also keeps the block's internal distances above H.
- **Translation by τ, excluding:**
  - integral cross-distances: countably many circles in τ;
  - coincidences: points;
  - mixed collinear triples: lines;
  - 3–1 concyclic quadruples: circles.
- **2–2 concyclic quadruples.** The circle determinant is a polynomial in τ. It is nonzero because it is nonzero at one translation:
  - for non-parallel pair directions, put a new point on the old line away from the old pair;
  - for parallel directions, use distinct parallel lines with different perpendicular bisectors. An isosceles trapezoid is cyclic exactly when the bisectors coincide.
- So the excluded set is a countable union of curves and zero sets of nonzero polynomials, which is null.

**Lemma 8 (three vertices have finitely many common neighbours), [l.470–484](paper.tex#L470-L484).**
- Put one vertex at 0, the others at v and w. They are linearly independent, since no three points are collinear.
- A common neighbour z has distances m, m+i, m+j with \|i\| ≤ \|v\| and \|j\| ≤ \|w\|, so there are finitely many (i,j).
- For fixed (i,j) the two displayed linear equations make z affine in m. So z lies on a line or is a single point, and admissibility allows at most two points on a line.

## 6. Theorem 9 ([l.498–587](paper.tex#L498-L587))

**Necessity, [l.522–532](paper.tex#L522-L532).**

| Claim | Why it holds |
|---|---|
| χ ≤ ℵ₀ | Colour by (⌊2x⌋, ⌊2y⌋). A cell has diameter √2/2 < 1, so two points in one cell are not at positive integer distance. |
| ω ≤ min(χ, M) | A clique is an admissible set with all distances integral, so it has at most M points. ω ≤ χ is trivial. |
| No infinite clique | Lemma 8 (or Anning–Erdős, [l.491–492](paper.tex#L491-L492)). |
| D ≥ 2 | Diameter 1 on an infinite vertex set means an infinite clique. |
| D ≥ 3 when χ = 2 (vertex rule) | Bipartite with diameter 2 means complete bipartite. If one part were finite, deleting it would leave no edges, so the diameter would be infinite. So both parts are infinite, and three vertices on one side have infinitely many common neighbours, contradicting Lemma 8. |
| D ≥ g−2 (vertex rule), D ≥ g−1 (edge rule) | Delete a vertex v of a shortest cycle C. A path P between v's two neighbours on C avoiding v, of length < g−2, would close with v to a cycle of length < g. The edge case is the same with one edge. |

**Sufficiency, [l.534–587](paper.tex#L534-L587).**

| Lines | Step | Why it holds |
|---|---|---|
| [535–545](paper.tex#L535-L545) | Seeds in every round: a g-cycle, an ω-clique, and for finite χ ≥ 3 a block with χ exactly and girth ≥ max{4,g} | The cycle: add vertices with Lemma 6, prescribing 0, then 1 neighbour, then 2 neighbours to close it. The clique: since ω ≤ M, an integral admissible set of size ω exists (subsets of integral admissible sets are integral admissible); placed by Lemma 7. The χ-block: Theorem 2 with k = χ−1 gives χ ≥ k+1; deleting one vertex lowers χ by at most one, so we can stop exactly at χ. The girth stays ≥ max{4,g}. For χ = ℵ₀, use blocks of unbounded finite χ. |
| [545](paper.tex#L545) | Colour blocks on insertion with χ colours | Each block has chromatic number ≤ χ. If g is odd then χ ≥ 3, as the statement requires ("g even if χ = 2"). |
| [550–560](paper.tex#L550-L560) | Paths: for every listed pair a fresh path of length D (or D−1 by parity when χ = 2), added with Lemma 6 | Interior vertices: one prescribed neighbour each, and two at the last step. The length is ≥ 2: under the vertex rule D ≥ b, and D−1 ≥ 2 when b = 3; under the edge rule D ≥ g−1 ≥ b too, since g ≥ 4 when χ = 2. With ≥ 3 colours, a path of length ≥ 2 can be coloured whatever the end colours are; with 2 colours, the parity choice does it. |
| [562–567](paper.tex#L562-L567) | No cycle shorter than g appears | When a path is added, its interior vertices have degree 2. So any new cycle runs through the whole new path and returns along an old path between its ends. Vertex rule: the ends are non-adjacent, so the old path has length ≥ 2 and the cycle has length ≥ D+2 ≥ g. A path of length D−1 occurs only when χ = 2; the cycle is then even and ≥ D+1 ≥ g−1, hence ≥ g since g is even. Edge rule: the old path has length ≥ 1, and D+1 ≥ g. |
| [568–569](paper.tex#L568-L569) | No clique exceeds ω | Look at the last vertex of a clique to be inserted. If it is a path vertex, it had ≤ 2 neighbours at insertion (Lemma 6 gives exactly the prescribed ones), so the clique has size ≤ 3. If it is a block vertex, the clique lies inside one block (blocks are induced and disjoint), so its size is ≤ ω. Size-3 cliques occur only when g = 3, which forces ω ≥ 3. Girth ≥ 4 excludes triangles when ω = 2 (T4). |
| [572–578](paper.tex#L572-L578) | Limit: admissibility, girth and the clique bound persist; diameter ≤ D after any allowed deletion | Each forbidden pattern is finite, so it would appear at a finite stage. Every pair is listed in every later round, so it gets infinitely many internally disjoint fresh paths, and a finite deletion misses one. Under the vertex rule, an adjacent pair that was never treated keeps its edge. |
| [580–586](paper.tex#L580-L586) | Diameter ≥ D: choose x, y in two different fresh blocks of the same round | Let π be an x–y path and Q the latest fresh path whose interior π uses. Q's interior vertices have only Q-edges among the edges π can use, so π contains all of Q: length ≥ D, or ≥ D−1 when χ = 2. In the bipartite case the end colours have relative parity D, so the length is ≥ D. New fresh blocks appear in every round, so such pairs avoid any finite deletion. |
| [589–593](paper.tex#L589-L593) | Examples | χ = ℵ₀, ω = 2, g = 4: D = max{2,2} = 2. Girth 6: max{2,4} = 4 under vertex deletions, and 6−1 = 5 with edges. |

## 7. Independent checks run on 25 December 2026

Our own scripts (`c130_graph.py`, `c130_constants.py`, `c130_lemma6.py`, `c130_spectrum.py`) are not part of this repository. We re-ran them on 25 December and got identical outputs. No repository code was run.

- **Lines and cycles (§2, Lemma 5).**
  - Exhaustive on J(q,m) for (q,m) = (2,2), (2,3), (2,4), (3,1), (3,2), (4,1).
  - Checked: every clique of size ≥ 3 lies in a line, each edge lies in exactly 2 lines, and the cycle counts lie below b_ℓ·μ/p and the triangle bound.
  - All closed walks of lengths 3–4 in four profiles: 48, 27, 369 and 24 walks, with 0 violations of "each touched coordinate is touched twice".
- **Constants (§3–4).**
  - b_4 = (4e)⁴c³d^{1−3γ} and the ratio identity, symbolically.
  - The largest admissible c is 0.01037, giving e²c = 0.077.
  - m·d^{−2γ} = 1 in (ii) and 1/2 in (iii).
  - log B/(d log q) → 1 in the three profiles. For example, (i) with q = 1000 gives 1.0000.
  - The ratio table of REVIEW.md: v/u^{3/10}, v^{5/3}/u^{1/6}, 1.
  - Theorem 2 for k = 2, 3, 5, 10, 100: a working a, L/μ ≤ 1/(4k), and a negative bracket. The Lemma 3 threshold is d ≥ 256k−2.
- **Lemma 6–8 algebra.**
  - sympy reproduces 2Lx = L²−1−2m, R(m), R(0) = −(L²−1)², the coefficients A and B, and A = k(k−1)L(L²−1) when c = kL.
  - An exact rational test with L = 7/3, six old points and m = 1..300: the two prescribed points are hit at every m, the other four never.
  - The 2–2 determinant of Lemma 7 is a nonzero polynomial of degree 2. In the parallel equal-chord case it is −8·t_x·t_y.
  - In Lemma 8, z is affine in m.
- **Combinatorial skeleton of Theorem 9.**
  - Blocks plus fresh paths per round, with the geometry replaced by "exactly the prescribed neighbours", the property Lemmas 6–7 supply.
  - Eight parameter sets: χ ∈ {2,3,4}, ω ∈ {2,3}, g ∈ {3,4,5,6}, both rules, D at the bound.
  - In all eight: the girth is exactly g, ω is exact, the colouring is proper, every treated pair is within D (also after deleting one vertex or one edge), and fresh-block pairs are at distance ≥ D.
  - **Negative control:** with D one below the bound, the girth drops to 4 in all three cases tried.

## 8. Suggested one-sentence additions (not applied to the paper)

- **G1, [l.385](paper.tex#L385).** After "sufficiently large in terms of k" add: "in particular d ≥ 256k, so that η = 1/(64k) ≥ 2/(m+1) as Lemma 3 requires."
- **G2, [l.316](paper.tex#L316).** "…at most μ/32, provided c² + 2(4e)⁴c³ ≤ 1/32 and e²c ≤ 1/2 (for example c = 1/100)."
- **G3, [l.336](paper.tex#L336).** "Note t ≥ ημ, since ημ ≍ N d^{−5/2}." This is the hypothesis of Lemma 4.
- **Terse spots:**
  - T1 ([l.358](paper.tex#L358)): B need not be monotone in the parameter, and the "first parameter with B > n" argument does not need it.
  - T2 ([l.412](paper.tex#L412)): Lemma 6 also keeps distances above H, because the new point can be taken arbitrarily far away.
  - T3: the d/d notation clash in Lemma 6.
  - T4 ([l.568](paper.tex#L568)): the last-inserted-vertex argument for cliques, as in §6.

## 9. A 35-minute route for the reviewer

1. [l.120–132](paper.tex#L120-L132): the clique-in-a-line argument. Lemma 5 and every clique count use it.
2. Lemma 5, [l.264–282](paper.tex#L264-L282): the "touched twice" observation and the ratio.
3. [l.302–316](paper.tex#L302-L316): m·d^{−2γ} ≤ 1 and the geometric sum with c ≈ 1/100.
4. [l.335–338](paper.tex#L335-L338): the (iii) exponent −(1/2+o(1))log d against 27A.
5. [l.365–371](paper.tex#L365-L371): the substitution, compared with the table in REVIEW.md.
6. Theorem 2, [l.375–392](paper.tex#L375-L392), with G1.
7. Lemma 6, two-neighbour case, [l.418–447](paper.tex#L418-L447). R(0) = −(L²−1)² and A = k(k−1)L(L²−1). Both are also Lean theorems (`affine_hits`, `three_hits`).
8. Theorem 9:
   - necessity, [l.522–532](paper.tex#L522-L532);
   - cycle lengths under new paths, [l.562–567](paper.tex#L562-L567);
   - the lower-bound pair, [l.580–586](paper.tex#L580-L586).

## 10. Limits of this guide

- We did not re-check Proposition 1, Lemmas 3–4 or the scales of (i) beyond spot checks. The review accepted them on 23–24 December, together with the specialization lemma and Tomon's Theorem 1.6.
- We did not build the Lean project or run `checks/distance.py`. The review audited the CI run.
- We did not check Tomon's Theorem 1.5 or the context paragraph at [l.394–399](paper.tex#L394-L399); no proof uses them.
- The Theorem 9 simulation is finite and combinatorial. It confirms the cycle, clique and distance bookkeeping, not the geometry, which Lemmas 6–7 carry.
- We did not re-search the literature for novelty beyond the paper's own context paragraph.

---

Prepared on 25 December 2026 with assistance from Anthropic's Claude.
