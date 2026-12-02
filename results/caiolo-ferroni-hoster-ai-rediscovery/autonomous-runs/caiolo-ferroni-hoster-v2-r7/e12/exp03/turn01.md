```python
from collections import Counter
from functools import cache
from itertools import product
from math import comb
import sympy as sp

# State: retained hub-edge mask (bit 0 = 12, bit 1 = 23), followed
# by counts of right neighborhoods 12, 13, 23, 123. Isolates never shrink.
@cache
def corank(s):
    e, a, b, c, k = s
    u, v = e & 1, e >> 1
    if 1 in (a+b+k+u, a+c+k+u+v, b+c+k+v):
        return -1  # not bridgeless
    pairs = 3 if k else sum((a+u > 0, b > 0, c+v > 0))
    return a+b+c+2*k+u+v-min(2, pairs)  # cycle rank of complement

@cache
def pair_rows(a, b, c):
    return [(i, j, l, comb(a,i)*comb(b,j)*comb(c,l))
            for i, j, l in product(range(a+1), range(b+1), range(c+1))]

@cache
def triple_rows(k):
    return [(i, j, l, n, comb(k,i)*comb(k-i,j)*comb(k-i-j,l)*comb(k-i-j-l,n))
            for i in range(k+1) for j in range(k-i+1)
            for l in range(k-i-j+1) for n in range(k-i-j-l+1)]

@cache
def column(s):
    d = corank(s)
    if d == 0:
        assert s == (0,0,0,0,0)
        return (1,), 1
    e, a, b, c, k = s
    shrinks = Counter()
    for i, j, l, w in pair_rows(a,b,c):
        for I, J, L, n, W in triple_rows(k):
            shrinks[i+I, j+J, l+L, n] += w*W
    assert sum(shrinks.values()) == 2**(a+b+c)*5**k

    sums = [[0]*max(1,v) for v in range(d)]
    mu = 0
    for f in range(4):
        if f & ~e:
            continue
        for counts, mult in shrinks.items():
            t = (f,) + counts
            if t == s:
                assert mult == 1
                continue
            v = corank(t)
            if v < 0:
                continue
            assert v < d
            h, mt = column(t)
            mu -= mult*mt
            row = sums[v]
            for i, z in enumerate(h):
                row[i] += mult*z

    # A H* = B: B_d = (-x)^d, A_g = (-1)^g (1 + ... + x^g).
    h = [0]*d + [(-1)**d]
    for v, row in enumerate(sums):
        gap = d-v
        for i, z in enumerate(row):
            signed = -(-1)**gap*z
            for j in range(gap+1):
                h[i+j] += signed
    assert h.pop() == 0
    assert h == h[::-1] and h[0] == (-1)**d*mu
    return tuple(h), mu

def forest_constant(m, e):
    # Independent constant-term check: a spanning set of the bond matroid
    # is the complement of a forest. Sum (-1)^|forest| by hub partition.
    ways = {(0,1,2): 1}
    def advance(options):
        nxt = Counter()
        for part, w in ways.items():
            for touched, sign in options:
                blocks = [part[i] for i in touched]
                if len(set(blocks)) != len(blocks):
                    continue  # creates a cycle
                p = tuple(min(blocks) if z in blocks else z for z in part)
                nxt[p] += sign*w
        return nxt
    for bit, pair in ((1,(0,1)), (2,(1,2))):
        if e & bit:
            ways = advance([((),1), (pair,-1)])
    options = [(tuple(i for i in range(3) if mask >> i & 1),
                (-1)**mask.bit_count()) for mask in range(8)]
    for _ in range(m):
        ways = advance(options)
    return (-1)**(m+2)*sum(ways.values())

def gamma(h):
    n = len(h)-1
    rem = list(h)
    g = []
    for i in range(n//2+1):
        z = rem[i]
        g.append(z)
        for j in range(n-2*i+1):
            rem[i+j] -= z*comb(n-2*i,j)
    assert not any(rem)
    return g

x = sp.Symbol("t")
def certificate(g):
    P = sp.Poly.from_list(g[::-1], gens=x, domain=sp.QQ)
    S = P.sqf_part()
    chain = [S, S.diff()]
    while not chain[-1].is_zero:
        rem = -chain[-2].rem(chain[-1])
        if rem.is_zero:
            break
        chain.append(rem.primitive()[1])  # divide only by positive content
    def variations(values):
        signs = [sp.sign(z) for z in values if z != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    left = variations([p.LC()*(-1)**p.degree() for p in chain])
    right = variations([p.eval(0) for p in chain])
    return P.degree(), S.degree(), left, right

print("m D rank G(ascending) degG degSqFree V(-inf) V(0)", flush=True)
for m in range(6,11):
    for e, D in ((0,"{}"), (1,"{12}"), (3,"{12,23}")):
        s = (e,0,0,0,m)
        r = 2*m-2+e.bit_count()
        assert corank(s) == r
        h, mu = column(s)
        assert h[0] == forest_constant(m,e) > 0
        g = gamma(h)
        print(m, D, r, g, *certificate(g), flush=True)
```
