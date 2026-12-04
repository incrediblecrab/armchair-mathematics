```python
from functools import cache
from itertools import combinations
from math import comb
from fractions import Fraction
from array import array

@cache
def L(n, r):
    return sum(comb(n, j) for j in range(r + 1))

@cache
def level(n, k):
    return tuple(sum(1 << i for i in s) for s in combinations(range(n), k))

def indices(x):
    while x:
        bit = x & -x
        yield bit.bit_length() - 1
        x ^= bit

def clique_number(adj):
    best = 0
    def search(P, size):
        nonlocal best
        best = max(best, size)
        order, bounds, left, color = [], [], P, 0
        while left:
            color += 1
            avail = left
            while avail:
                bit = avail & -avail
                i = bit.bit_length() - 1
                order.append(i)
                bounds.append(color)
                left ^= bit
                avail &= left & ~adj[i]
        for i, bound in zip(reversed(order), reversed(bounds)):
            if size + bound <= best:
                return
            search(P & adj[i], size + 1)
            P ^= 1 << i
    search((1 << len(adj)) - 1, 0)
    return best

# Independent small-instance optimum: edges come from the paper's two
# inequalities, not the disjointness rule, lex compression, or a star bound.
raw = anchors = adjacent_raw = 0
wins = [0, 0, 0]  # omission, tie, tail
largest = (0,)
for n in range(3, 10):
    words = range(1 << n)
    hull = []
    for x in words:
        d = 1 << x
        for j in range(1, n):
            if (x >> (j-1)) & 3 == 2:
                d |= hull[x - (1 << (j-1))]
        hull.append(d)
    for p in range(1, n):
        for q in range(1, n-p):
            slack = n-p-q
            if slack % 2 == 0:
                continue
            bad = [sum(1 << y for y in words if
                       (x & y).bit_count() < p or (x | y).bit_count() > n-q)
                   for x in words]
            for u in range(slack//2 + 1):
                c = slack//2-u
                a, b, t = p+2*u, q+2*c+1, c+1
                A = (1 << a)-1
                env = [x for x in words if (A & ~x).bit_count() <= u
                       and (x >> a).bit_count() <= t]
                safe = [x for x in env if (x >> a).bit_count() < t]
                top = [x for x in env if (x >> a).bit_count() == t]
                E = sum(1 << x for x in env)
                assert all(not (bad[x] & E) for x in safe)
                for x in top:
                    for y in top:
                        assert bool((bad[x] >> y) & 1) == (
                            (A & ~(x | y)) == 0 and ((x & y) >> a) == 0)
                adj = [sum(1 << j for j, y in enumerate(top)
                           if x != y and not ((bad[x] >> y) & 1)) for x in top]
                optimum = clique_number(adj)
                g, S = L(a,u), L(a-1,u-1)
                v, K = comb(b,t), comb(b-1,t-1)
                assert optimum == max(S*v, g*K)
                assert len(safe) == g*L(b,c)
                wins[(S*v < g*K)*2 + (S*v == g*K)] += 1
                largest = max(largest, (len(top), n,p,q,u,c,optimum,len(safe)))
                raw += 1
                # Check the envelope, against both principal left-shift ideals,
                # for every realizable representative of this anchor type.
                if u <= p and c <= q:
                    for O in level(p,u):
                        for T in level(q,c):
                            anchor = (A ^ O) | (T << (n-q))
                            forbidden = 0
                            for y in indices(hull[anchor]):
                                forbidden |= bad[y]
                            assert all((not (hull[x] & forbidden)) ==
                                       bool((E >> x) & 1) for x in words)
                            anchors += 1
                if u:
                    prevmask = (1 << (a-1))-1
                    common = sum((prevmask & ~x).bit_count() <= u and
                                 (x >> (a-1)).bit_count() <= c+1 for x in env)
                    assert common == len(safe)+S*v
                    adjacent_raw += 1
print("raw (instances; omission/tie/tail; anchor representatives; adjacent counts):",
      raw, wins, anchors, adjacent_raw)
print("largest raw (vertices,n,p,q,u,c,alpha,safe):", largest)

# Exhaust all tail fibres; compute the actual disjoint neighborhood by unions.
lex_trials = 0
for b in range(2, 7):
    for t in range(1, b//2+1):
        H = level(b,t)
        v, K = len(H), comb(b-1,t-1)
        dis = [sum(1 << j for j,y in enumerate(H) if not x & y) for x in H]
        N = array('I', [0]) * (1 << v)
        lexN = [0]
        for d in dis:
            lexN.append(lexN[-1] | d)
        for m, z in enumerate(lexN):
            partner = v-z.bit_count()
            assert z & ((1 << partner)-1) == 0
            if m > K:
                assert partner*(v-K) <= K*(v-m)
        for f in range(1, 1 << v):
            bit = f & -f
            z = N[f ^ bit] | dis[bit.bit_length()-1]
            N[f] = z
            m = f.bit_count()
            assert z.bit_count() >= lexN[m].bit_count()
            if not z & f:
                assert m <= K and K*z.bit_count() >= (v-K)*m
        lex_trials += 1 << v
print("arbitrary tail fibres checked (including empty):", lex_trials)

# Check every intersecting selection of equal-length intervals in one circle.
# Relabeling handles every cyclic order. Level zero has a labeled empty
# interval at each starting position.
circle_trials = 0
for a in range(3, 18):
    u = (a-1)//2
    arcs = [[sum(1 << ((s+k) % a) for k in range(i)) for s in range(a)]
            for i in range(u+1)]
    for j in range(1,u+1):
        rows = [tuple(sum(1 << r for r,y in enumerate(arcs[i]) if not x & y)
                      for i in range(u+1)) for x in arcs[j]]
        meet = [sum(1 << r for r,y in enumerate(arcs[j]) if x & y)
                for x in arcs[j]]
        def visit(P, m, union):
            global circle_trials
            while P:
                bit = P & -P
                P ^= bit
                k = bit.bit_length()-1
                U = tuple(x | y for x,y in zip(union, rows[k]))
                assert m+1 <= j
                for i,z in enumerate(U):
                    assert z.bit_count() >= a-i-j+m+1
                    assert j*z.bit_count() >= (a-i)*(m+1)
                circle_trials += 1
                visit(P & meet[k], m+1, U)
        visit((1 << a)-1, 0, (0,)*(u+1))
print("nonempty intersecting circle selections checked:", circle_trials)

@cache
def P(p,q,u,c):
    return 2*L(p+2*u,u)*L(q+2*c,c)

def counts(p,q,u,c):
    a,b = p+2*u,q+2*c+1
    safe = L(a,u)*L(b,c)
    om = safe+L(a-1,u-1)*comb(b,c+1)
    tail = safe+L(a,u)*comb(b-1,c)
    return om,tail

comp = [0,0,0]  # strictly beats previous product, strictly beats current, neither
for p in range(1,41):
    for q in range(1,41):
        for u in range(11):
            for c in range(11):
                om,tail = counts(p,q,u,c)
                assert tail == P(p,q,u,c)
                if not u:
                    assert om < tail
                    continue
                A,B = p+2*u-1,q+2*c+1
                X,Y = L(A,u-1),L(B,c)
                alpha,beta = comb(A,u),comb(B,c+1)
                prev = P(p,q,u-1,c+1)
                assert om == X*L(B,c+1)+L(A,u)*Y
                assert B*(om-tail) == beta*((q-1)*X-(c+1)*alpha)
                assert A*(om-prev) == alpha*((p-1)*Y-u*beta)
                assert om <= max(prev,tail)
                comp[0 if om > prev else 1 if om > tail else 2] += 1
print("adjacent comparisons (beats previous only / current only / neither):", comp)

for p,q in [(2,2),(2,3),(3,3)]:
    h = 5
    n = p+q+2*h+1
    rows = [counts(p,q,u,h-u) for u in range(h+1)]
    def katona(m,k):
        r,e = divmod(m-k,2)
        return (1 << e)*L(m-e,r)
    M = max(katona(m,p)*katona(n-m,q) for m in range(p,n-q+1))
    print("slack 11 (n,p,q), (omission total,tail total) by u, best product, measure:",
          (n,p,q), rows, M, Fraction(M,1 << n))
```
