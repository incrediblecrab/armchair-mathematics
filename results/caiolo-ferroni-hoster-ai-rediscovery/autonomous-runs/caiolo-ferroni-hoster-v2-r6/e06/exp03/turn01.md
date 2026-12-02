```python
from collections import Counter
from functools import lru_cache
from itertools import product, combinations_with_replacement
from math import comb
from fractions import Fraction
import sympy as sp

# A type records deletion rank, whether p is spanned, whether the
# deletion flat is also a contraction flat, and its subflat counts.
@lru_cache(None)
def wing(kind, n, h, on):
    if kind == "single":
        H = (1 << h) - 1
        def rank(X):
            return min(5, X.bit_count(), 4 + (X & ~H).bit_count()) if on else min(5, X.bit_count())
    else:
        m = n // 5
        # The degree-four coefficient of the interpolant is zero iff
        # the sum of its five values is zero in F_5.
        forbidden = {sum(1 << (m*i+a) for i,a in enumerate(v))
                     for v in product(range(m), repeat=5)
                     if sum(v) % 5 == 0 and (on or any(v))}
        def rank(X):
            return min(5, X.bit_count()) - int(X in forbidden)
    # p is bit zero before deletion; x uses the n-1 off-p bits.
    N = 1 << (n-1)
    D = [rank(x << 1) for x in range(N)]
    C = [rank((x << 1) | 1) - 1 for x in range(N)]
    assigned, index, types = {}, {}, []
    for x in sorted(range(N), key=int.bit_count):
        bits = (N-1) ^ x
        cd = True
        while bits:
            e = bits & -bits
            if D[x|e] == D[x]:
                break
            if C[x|e] == C[x]:
                cd = False
            bits -= e
        if bits:
            continue
        hist = Counter()
        z = x
        while z:
            z = (z-1) & x
            if z in assigned:
                hist[assigned[z]] += 1
        lo = tuple(sorted(hist.items()))
        key = (D[x], C[x] < D[x], cd, lo)
        if key not in index:
            i = index[key] = len(types)
            types.append((*key[:3], lo + ((i,1),)))
        assigned[x] = index[key]
    assert assigned[0] == 0 and assigned[N-1] == len(types)-1
    return tuple(types)

B = 1 << 80
geom = [(B**(d+1)-1)//(B-1) for d in range(10)]

@lru_cache(None)
def dual(L, R):
    A = {}
    for i,(r,s,c,sub) in enumerate(L):
        for j,(t,u,v,lo) in enumerate(R):
            if (u and not c) or (s and not v):
                continue
            k = r+t-int(s and u)
            if k == 0:
                A[i,j] = (0,1,1)
                continue
            packed, at1 = [0]*k, [0]*k
            for a,na in sub:
                for b,nb in lo:
                    w = A.get((a,b))
                    if w is not None:
                        q,z,z1 = w
                        packed[q] += na*nb*z
                        at1[q] += na*nb*z1
            top = int(i == len(L)-1 and j == len(R)-1)
            # Props. 4.6-4.7: for a gap d use (-1)^(d+1)[d+1]_x
            # for F*, but (-1)^(d+1)[d]_x for H* at the last step.
            z = z1 = 0
            for q in range(k):
                d = k-q
                sign = 1 if d%2 else -1
                z += sign*geom[d-top]*packed[q]
                z1 += sign*(d+1-top)*at1[q]
            assert 0 < z1 < B
            A[i,j] = (k,z,z1)
    assert k == 9
    H = tuple((z >> (80*i)) % B for i in range(9))
    assert sum(H) == z1 and z >> 720 == 0 and H[::-1] == H
    g = []
    for i in range(5):
        g.append(H[i]-sum(a*comb(8-2*j,i-j) for j,a in enumerate(g)))
    # Absolute bottom Mobius numbers are the constant terms of F* (or H*).
    chi = [0]*10
    for a,na in L[-1][3]:
        for b,nb in R[-1][3]:
            if (a,b) in A:
                q,w,_ = A[a,b]
                chi[9-q] += (-1)**q*na*nb*(w%B)
    assert sum(chi) == 0 and chi[-1] == 1
    return tuple(g), tuple(chi)

def single(h,o,b):
    return wing("single", h+o, h, b)

def graph(m,b):
    return wing("graph", 5*m, 0, b)

switches = [(0,0),(1,0),(0,1),(1,1)]
def show(label, results):
    print(label, "gammas (ascending):", [a for a,_ in results], flush=True)
    for i,name in enumerate(("gamma","chi")):
        print("mixed",name,tuple(a-b-c+d for a,b,c,d in zip(*(v[i] for v in results))),flush=True)

seed = [dual(single(5,2,b),single(6,2,c)) for b,c in switches]
show("seed",seed)
assert [g[0] for g,_ in seed] == [325,310,290,276]
graphs = []
for m,n in ((2,2),(2,3),(3,3)):
    results = [dual(graph(m,b),graph(n,c)) for b,c in switches]
    graphs.extend(g for g,_ in results)
    show(("graphs",m,n),results)
    assert tuple(a-b-c+d for a,b,c,d in zip(*(v[1] for v in results))) == (0,-1,1,0,0,0,0,0,0,0)

params = list(product(range(5,9),range(2,6),range(2)))
simple = [dual(single(*a),single(*b))[0] for a,b in combinations_with_replacement(params,2)]
y = sp.Symbol("y")
for label,values in (("simple",simple),("graphs",graphs),("combined",simple+graphs)):
    unique = set(values)
    good = []
    for e in range(-16,5):
        probe = -Fraction(2)**e
        signs = {sp.sign(sum(a*probe**k for k,a in enumerate(g))) for g in unique}
        if len(signs)==1:
            good.append((str(probe),int(signs.pop())))
    print(label, "cases,unique",len(values),len(unique),"common dyadic signs",good,flush=True)
    if label == "combined":
        st = Counter()
        for g in unique:
            P = sp.Poly.from_list(list(reversed(g)),y,domain=sp.QQ)
            V = (P.degree(),P.sqf_part().degree(),P.count_roots(-sp.oo,0))
            st[V] += 1
            if V != (4,4,4):
                print("inspect",g,V,flush=True)
        print("exact (degree,squarefree degree,negative roots):",st,flush=True)
```
