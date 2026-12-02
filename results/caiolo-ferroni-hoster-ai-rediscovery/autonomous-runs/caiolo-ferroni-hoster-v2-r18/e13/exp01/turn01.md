```python
from functools import cache
from itertools import accumulate
from fractions import Fraction
import sympy as sp

Q = sp.Symbol("Q")
D = [v for i in range(6) for v in (1 << i, 63 ^ (1 << i))]

# Binary column ranks are unchanged by extension to F_4.
rank = [0] * (1 << 12)
basis = [()] * (1 << 12)
for s in range(1, 1 << 12):
    b = s & -s
    old = basis[s ^ b]
    v = D[b.bit_length() - 1]
    for u in old:
        v = min(v, v ^ u)
    basis[s] = tuple(sorted(old + (v,), reverse=True)) if v else old
    rank[s] = len(basis[s])

@cache
def gb(q, n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gb(q, n-1, k-1) + q**k * gb(q, n-1, k)

def submasks(s):
    i = s
    while True:
        yield i
        if not i:
            break
        i = (i-1) & s

@cache
def down(q, d, s, v):
    # Inside a fixed d-space containing precisely the marked points s:
    # number of v-spaces containing precisely i, by subset Möbius inversion.
    masks = list(submasks(s))
    a = {i: gb(q, d-rank[i], v-rank[i]) for i in masks}
    bits = s
    while bits:
        b = bits & -bits
        bits ^= b
        for i in masks:
            if i & b:
                a[i ^ b] -= a[i]
    assert min(a.values()) >= 0 and sum(a.values()) == gb(q, d, v)
    return tuple((i, n) for i, n in a.items() if n)

@cache
def graphs(q, d, s, earlier):
    # In a fixed final projection U of type (d,s), count projected graph
    # flags together with their final kernel K, indexed by dim K.
    # A single injection U/K -> F_Q will assign heights to the entire flag.
    if d == 0:
        assert not earlier and not s
        return (1,)
    v = earlier.bit_length()
    rest = earlier ^ (1 << (v-1)) if v else 0
    ans = [0] * (d+1)
    for t in range(max(v, rank[s]), d+1):
        a = d-t
        # The previous projection V is already spanned by retained points.
        # The final span condition is V + K + <s> = U. Insert an intermediate
        # T containing that sum, weighted by mu(T,U), to enforce equality.
        w = (-1)**a * q**(a*(a-1)//2) * gb(q, d-rank[s], t-rank[s])
        for i, n in down(q, t, s, v):
            for l, z in enumerate(graphs(q, v, i, rest)):
                if not z:
                    continue
                for b in range(t-v+1):
                    # K <= T with prescribed l-dimensional intersection
                    # with V and with dim K = l+b.
                    ans[l+b] += w*n*z*gb(q, t-v, b)*q**(b*(v-l))
    assert min(ans) >= 0
    return tuple(ans)

@cache
def graph_prefix(q, marks, mask):
    if not mask:
        return (1, 0, 0, 0, 0, 0)
    d = mask.bit_length()
    earlier = mask ^ (1 << (d-1))
    ans = [0]*6
    for s, n in down(q, 6, marks, d):
        for h, z in enumerate(graphs(q, d, s, earlier)):
            ans[d-h] += n*z
    return tuple(ans)

def flag(q, marks, mask):
    # Partition each proper-rank flag at its first apex-containing flat.
    # An apex flat of rank a has an arbitrary (a-1)-dimensional projection.
    ranks = [i+1 for i in range(5) if mask >> i & 1]
    ans = [0]*6
    prefix = 0
    for cut in range(len(ranks)+1):
        d = prefix.bit_length()
        mult = 1
        for a in ranks[cut:]:
            mult *= gb(q, 6-d, a-1-d)
            d = a-1
        for c, n in enumerate(graph_prefix(q, marks, prefix)):
            ans[c] += mult*n
        if cut < len(ranks):
            prefix |= 1 << (ranks[cut]-1)
    return ans

def gamma_weights(mask):
    # H* = T^{-1} Z(-x), T_p=(-1)^p(1+...+x^p). A proper flag
    # contributes (-1)^(7+m) [6-last]_x times product [gap+1]_x,
    # where [a]_x=1+...+x^(a-1). Only degrees 0,1,2 are needed.
    r = [0] + [i+1 for i in range(5) if mask >> i & 1]
    lengths = [b-a+1 for a,b in zip(r,r[1:])] + [6-r[-1]]
    h = [(-1)**(6+len(r)), 0, 0]
    for n in lengths:
        h = [sum(h[max(0,i-n+1):i+1]) for i in range(3)]
    A = h[0]
    B = h[1]-5*A
    return A, B, h[2]-10*A-3*B

def poly(e):
    return sp.Poly(e, Q, domain=sp.ZZ)

def isolate(p, q):
    return p.intervals(inf=q, eps=sp.Rational(1, 10**6)) if p.degree() > 0 else []

for q in (2,4):
    inject = [poly(1)]
    for i in range(5):
        inject.append(inject[-1]*poly(Q-q**i))
    for j in range(1,7):
        marks = (1 << (2*j))-1
        flags = [flag(q, marks, m) for m in range(32)]
        assert flags[1] == [gb(q,6,1)+1, 2*j, 0, 0, 0, 0]
        g = [[sum(gamma_weights(m)[i]*flags[m][c] for m in range(32))
              for c in range(6)] for i in range(3)]

        # Check the incidence inversion against the independent flag-h transform.
        beta = [a.copy() for a in flags]
        for b in (1,2,4,8,16):
            for m in range(32):
                if m & b:
                    beta[m] = [x-y for x,y in zip(beta[m], beta[m ^ b])]
        for i in range(3):
            sets = [m for m in range(16) if m.bit_count()==i and not m & (m<<1)]
            assert g[i] == [sum(beta[31 ^ m][c] for m in sets) for c in range(6)]

        A,B,C = [sum((n*p for n,p in zip(row, inject)), poly(0)) for row in g]
        delta = B*B-4*A*C
        assert all(p.eval(q)>0 and not isolate(p,q) for p in (A,B,C))
        rr = isolate(delta,q)
        # Exact signs on components between the isolating intervals.
        left = sp.Integer(q)
        signs = []
        for (lo,hi),m in rr:
            if left < lo:
                signs.append((left, lo, sp.sign(delta.eval((left+lo)/2))))
            left = hi
        signs.append((left, "+inf", sp.sign(delta.eval(left+1))))
        last = max([hi for (lo,hi),m in rr]+[q])
        hits = []
        k = 1
        while q**k <= last or k == 1:
            if delta.eval(q**k)<0:
                hits.append(k)
            k += 1
        if delta.LC()<0:
            hits.append(("all k >=", k))

        # Exact minimum normalized discriminant on powers, including the
        # limiting value: only powers bracketing a stationary point matter.
        stationary = delta.diff()*B-2*delta*B.diff()
        candidates = {1}
        for (lo,hi),m in isolate(stationary,q):
            k = 1
            while q**(k+1) < lo:
                k += 1
            while q**k <= hi:
                candidates.add(k)
                k += 1
            candidates.add(k)
        ratios = [(Fraction(int(delta.eval(q**k)),int(B.eval(q**k))**2),str(k))
                  for k in candidates]
        lim = sp.limit(delta.as_expr()/B.as_expr()**2,Q,sp.oo)
        ratios.append((Fraction(lim),"infty"))
        print("q,j =",q,j,"; A,B,C in ascending monomial coefficients:",
              [list(reversed(p.all_coeffs())) for p in (A,B,C)])
        print("  Delta roots on [q,infty):",rr,"; signs:",signs,
              "; hit k:",hits,"; min (Delta/B^2,k):",min(ratios),flush=True)
        for k in hits:
            if isinstance(k,int):
                h = q**k
                print("  HIT Q,ABC,Delta =",h,[p.eval(h) for p in (A,B,C)],delta.eval(h))
                print("  32 flag counts =",[sum(n*p.eval(h) for n,p in zip(row,inject))
                                           for row in flags],flush=True)
```
