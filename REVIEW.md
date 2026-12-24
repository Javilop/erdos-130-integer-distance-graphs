# The two inputs to Theorem 1(i)

[Paper, first release](https://github.com/Javilop/erdos-130-integer-distance-graphs/blob/0141b44f6d344eb4f089bf3215be5785f2b5130f/paper.pdf) · [Realization, Proposition 1](paper.tex#L143-L206) · [Review efft9h](https://erdosproblemaday.com/submission/efft9h)

## One parameter tuple for all the nonedges

[Lloyd.H, Lemma 5.1, statement and proof](https://github.com/cat-stack-boop/erdos-130-lean/blob/6c2ef710974315eda33abe4e34c7b4ed04268b2a/paper/sections/simultaneous-specialization.tex#L7-L106). Take a nonempty open box in real $d$-space and two finite lists of nonzero polynomials over $\mathbb Q$ in $d$ variables. In the first list, exclude polynomials of the form $cR^2$ with $c\in\mathbb Q^\times$ and $R$ a polynomial over $\mathbb Q$. At a single rational point inside the box every polynomial from the first list can be made nonsquare in $\mathbb Q$ and every polynomial from the second list nonzero.

Here is Lloyd.H's arithmetic argument in the form needed for [Proposition 1](paper.tex#L143-L206). We can choose the box freely, so integer parameters suffice. Write a squared nonedge length as $P/Q$ with rational polynomial numerator and denominator.

1. Put $PQ$ in the first list. The argument with at least three nonzero coefficients in [the proof](paper.tex#L189-L199) gives a prime factor of odd order in the rational function over $\mathbb C$. Multiplication by $Q^2$ preserves its parity, so $PQ$ cannot be a constant times a square. Put every denominator and the nonzero polynomials excluding coincident points, collinear triples and concyclic quadruples in the second list.
2. For each first-list polynomial take an irreducible nonconstant factor $g$ of odd multiplicity over $\mathbb Q$. Write the polynomial as $c g^{2a+1}h$ with $g,h$ integral, $c$ a nonzero rational and $g\nmid h$. Choose one variable in which $g$ has positive degree. The other coordinates can be specialized to integers preserving that degree and keeping both resultants with $g'$ and $h$ nonzero. Here $g'$ is the derivative in the chosen variable. The resultants before specialization are nonzero by irreducibility, coprimality and characteristic zero.
3. Choose a different prime for each first-list polynomial, avoiding the leading coefficient, the two nonzero resultants, and the numerator and denominator of $c$. The specialized $g$ has a root modulo some such prime $p$. Indeed, given any product $D$ of forbidden primes and $A=g(b)\ne0$, the integers $g(b+ADj)/A$ are $1$ modulo $D$ and grow unboundedly in absolute value. A prime divisor outside $D$ supplies a root. It is simple, and $h$ is nonzero there. All but one lift modulo $p^2$ give $g$ valuation one, so the first-list value has odd valuation.
4. Combine the chosen vectors coordinate by coordinate modulo the different $p^2$. The resulting product of arithmetic progressions avoids the zero set of the product of the second list at some point, by induction on the number of variables. Odd valuations persist there. With an empty first list we can start with the whole integer lattice.

Thus $P/Q=(PQ)/Q^2$ stays nonsquare at every nonedge. All edge lengths are rational by the chord identity in Proposition 1. Multiplying the configuration by a common denominator makes the edges integral while the nonedge lengths remain irrational. This proves the required specialization without any bound on the resulting coordinates.

## Comparison on the number of points

[Tomon, Theorem 1.6, p. 5](https://arxiv.org/pdf/2610.03517v2#page=5). Write $u=\log n$ and $v=\log u$. For infinitely many $n$ there are $n$ planar points with no collinear triple or concyclic quadruple whose integer-distance graph satisfies $\alpha\le Cnv/\sqrt u$ and hence $\chi\ge c\sqrt u/v$, with absolute positive constants. [Section 6 of the paper](https://arxiv.org/pdf/2610.03517v2) constructs the set inside an integer grid.

Our [Theorem 1](paper.tex#L66-L83) has the same general-position conditions and applies to all sufficiently large $n$. Divide the three upper bounds for $\alpha/n$ by $v/\sqrt u$.

| Part | Additional restriction | Ratio of bound functions |
| --- | --- | --- |
| (i) | $K_4$-free | $v/u^{3/10}\to0$ |
| (ii) | Girth at least $c(u/v)^{1/3}$ | $v^{5/3}/u^{1/6}\to0$ |
| (iii) | Girth at least $c\sqrt u$ | $1$ |

The improvement in the first two rows concerns the dependence on $n$. We claim no grid-size bound. This note explains two inputs to the existing result. The formal checks cover only the distance and incidence lemmas listed in [the repository](README.md).
