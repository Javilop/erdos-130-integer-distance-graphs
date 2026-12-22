#!/usr/bin/env python3
"""Independent finite sanity checks. No external dependencies. Python >= 3.10."""
from itertools import combinations, product
from math import comb, log


def require(ok):
    if not ok:
        raise AssertionError("finite check failed")


def johnson(r):
    sets = list(map(frozenset, combinations(range(2*r), r)))
    return [sum(1 << j for j, b in enumerate(sets) if len(a-b) == 1) for a in sets]


def count_edges(adj):
    n = len(adj)
    tallies = bytearray(1 << n)
    r = 3
    for s in range(1, 1 << n):
        v = (s & -s).bit_length() - 1
        tail = s & (s-1)
        e = tallies[tail] + (adj[v] & tail).bit_count()
        tallies[s] = e
        u = s.bit_count()
        require(n*(2*e+r*u) >= r*(r+1)*u*u)
    require(tallies[-1]*2 == n*r*r)
    return len(tallies)


def fingerprint(adj, independent):
    left = (1 << len(adj))-1
    selected = 0
    while left.bit_count()*3 > 2*len(adj):
        v = max((i for i in range(len(adj)) if left >> i & 1),
                key=lambda i: (left & adj[i]).bit_count())
        left ^= 1 << v
        if independent >> v & 1:
            selected |= 1 << v
            left &= ~adj[v]
    return selected, left


def independent_sets(adj):
    def visit(rest, old):
        yield old
        while rest:
            bit = rest & -rest
            rest -= bit
            v = bit.bit_length()-1
            yield from visit(rest & ~adj[v], old | bit)
    count = 0
    for s in visit((1 << len(adj))-1, 0):
        record, left = fingerprint(adj, s)
        require(not (record & left))
        require((s & ~(record | left)) == 0)
        require(fingerprint(adj, record) == (record, left))
        require(record.bit_count() <= 1+2*len(adj)*log(1.5)/9)
        count += 1
    return count


def closed_walks(r):
    a = johnson(r)
    n = len(a)
    totals = [1] + [0]*(n-1)
    for ell in range(1, 9):
        totals = [sum(totals[j] for j in range(n) if row >> j & 1) for row in a]
        if ell >= 3:
            pairing = 1
            for i in range(1, 2*ell, 2):
                pairing *= i
            require(totals[0] <= pairing*(2*r)**ell <= (4*ell*r)**ell)
    require(n == comb(2*r, r))


def polynomial(L, c, d, k):
    A = (c*c+d*d-k*k)*L-c*(L*L-1)
    B = 2*(c-k*L)
    return B*B-4*d*d*(L*L-1), 2*A*B-4*d*d*(L*L-1), A*A+d*d*(L*L-1)**2


def geometry():
    cases = 0
    for L, c, d, k in product(range(2, 13), range(-12, 13), range(-6, 7), range(-9, 10)):
        a, b, e = polynomial(L, c, d, k)
        require(((a, b, e) == (0, 0, 0)) == ((c, d, k) in [(0, 0, 0), (L, 0, 1)]))
        for m in (-1, 0, 1, 5, 23):
            X = L*L-1-2*m
            Y2 = (2*L*m)**2-X*X
            value = (X-2*L*c)**2 + Y2 + (2*L*d)**2 - (2*L*(m+k))**2
            require(value**2 - (4*L*d)**2*Y2 == (4*L)**2*(a*m*m+b*m+e))
        cases += 1
    # Loss of rigidity for a degenerate focal distance.
    require(polynomial(1, 3, 0, 3) == (0, 0, 0))
    return cases


def multislice(q, m):
    """Compare support tests, swap adjacency and line construction."""
    counts = [m]*q

    def words(prefix):
        if len(prefix) == q*m:
            yield prefix
        for i in range(q):
            if counts[i]:
                counts[i] -= 1
                yield from words(prefix+(i,))
                counts[i] += 1
    vertices = list(words(()))
    lookup = {s:i for i, s in enumerate(vertices)}
    lines = {}
    neighbors = [set() for _ in vertices]
    for i, x in enumerate(vertices):
        for a,b in combinations(range(len(x)), 2):
            if x[a] != x[b]:
                y = list(x)
                y[a],y[b] = y[b],y[a]
                neighbors[i].add(lookup[tuple(y)])
        for a,c in product(range(len(x)),range(q)):
            if c != x[a]:
                y = list(x)
                y[a] = c
                lines.setdefault(tuple(y), []).append(i)
    for row in neighbors:
        require(2*len(row) == q*m*(q*m-m))
    for line in lines.values():
        require(len(line) == m+1)
    for size in (2,3,4):
        def extend(prefix, todo):
            if len(prefix) == size:
                yield prefix
                return
            for u in todo:
                yield from extend(prefix+(u,),{v for v in todo & neighbors[u] if v > u})
        predicted = {}
        for row in lines.values():
            for clique in combinations(row, size):
                predicted[clique] = predicted.get(clique, 0) + 1
        require(set(extend((),set(range(len(vertices))))) == set(predicted))
        require(all(v == (2 if size == 2 else 1) for v in predicted.values()))
    return len(vertices), len(lines), len(predicted)


def four_cliques(r):
    n = 2*r
    sets = list(map(frozenset, combinations(range(n), r)))
    index = {x:i for i, x in enumerate(sets)}
    cliques = set()
    for size in (r-1,r+1):
        for base in map(frozenset, combinations(range(n), size)):
            line = [index[s] for s in sets if len(base ^ s) == 1]
            require(len(line) == r+1)
            for block in combinations(line, 4):
                require(block not in cliques)
                cliques.add(block)
    adj = johnson(r)
    def extend(prefix, todo):
        if len(prefix) == 4:
            yield prefix
            return
        while todo:
            bit = todo & -todo
            i = bit.bit_length()-1
            todo -= bit
            yield from extend(prefix+(i,),todo & adj[i])
    require(cliques == set(extend((), (1 << len(sets))-1)))
    by_edge = {}
    overlap = set()
    for block in cliques:
        for edge in combinations(block,2):
            for old in by_edge.setdefault(edge, []):
                union = set(old) | set(block)
                complete = all(adj[a] >> b & 1 for a,b in combinations(union,2))
                require(complete or len(union) == 6)
                overlap.add(tuple(sorted((block, old))))
            by_edge[edge].append(block)
    return len(cliques),len(overlap)


def paths():
    cases = 0
    for g, stronger, bipartite in product(range(3, 35), [False, True], [False, True]):
        if bipartite and g % 2:
            continue
        low = g-1 if stronger else max(3 if bipartite else 2, g-2)
        for D in range(low, low+10):
            for old in range(1 if stronger else 2, 20):
                added = D-int(bipartite and (D-old) % 2)
                require(2 <= added <= D and added+old >= g)
                require(not bipartite or (added+old) % 2 == 0)
                cases += 1
    return cases


if __name__ == "__main__":
    for q, m in [(2,3),(3,2),(3,3),(4,2)]:
        print("Profile", q, m, "vertices, lines and four-cliques:", multislice(q,m))
    for r in (3, 4, 5):
        print("Rank", r, "four-cliques and overlapping pairs:", four_cliques(r))
    graph = johnson(3)
    print("Induced vertex sets in J(6,3):", count_edges(graph))
    print("Independent sets including the empty set:", independent_sets(graph))
    for rank in range(1, 6):
        closed_walks(rank)
    print("Closed walk bounds checked for ranks 1 to 5 and lengths 3 to 8.")
    print("Geometry parameter tuples:", geometry())
    print("Path and parity checks:", paths())
