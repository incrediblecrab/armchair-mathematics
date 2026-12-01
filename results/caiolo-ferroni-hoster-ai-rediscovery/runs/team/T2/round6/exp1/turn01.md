```python
from itertools import combinations, permutations
from collections import Counter
from fractions import Fraction
from math import gcd, comb
import numpy as np
from scipy.sparse import csr_matrix
import sympy as sp

V = tuple(range(1, 7))
T = tuple(combinations(V, 3))
B = frozenset(tuple(map(int, s)) for s in
              "123 126 135 145 146 234 245 256 346 356".split())
N = tuple(sorted(set(T) - B))
copies, aut = set(), []
for perm in permutations(V):
    def image(t):
        return tuple(sorted(perm[v-1] for v in t))
    C = frozenset(map(image, B))
    copies.add(C)
    if C == B:
        aut.append(tuple(N.index(image(t)) for t in N))
print("automorphisms, labelled RP2 copies:", len(aut), len(copies), flush=True)

# Projection onto edges not incident to vertex 1 is injective on cycles:
# a cycle in its kernel would be supported on a star.
edges = tuple(combinations(V[1:], 2))
def column(t):
    i,j,k = t
    entries = {(i,j):1, (i,k):-1, (j,k):1}
    return tuple(entries.get(e, 0) for e in edges)
def qadd(basis, v):
    for i, row in enumerate(basis):
        a = v[i]
        if not a:
            continue
        if row is None:
            div = gcd(*v)
            v = tuple(x // div for x in v)
            return basis[:i] + (v,) + basis[i+1:]
        b = row[i]
        v = tuple(b*x - a*y for x,y in zip(v,row))
    return basis
def badd(basis, v):
    while v:
        i = v.bit_length()-1
        if not basis[i]:
            return basis[:i]+(v,)+basis[i+1:]
        v ^= basis[i]
    return basis

def ranks(E):
    n = len(E)
    qcols = tuple(map(column, E))
    bcols = tuple(sum(1<<j for j,x in enumerate(v) if x) for v in qcols)
    Q, F = (np.empty(1<<n, dtype=np.int8) for _ in range(2))
    def visit(start, mask, q, b, rq, rb):
        Q[mask], F[mask] = rq, rb
        for j in range(start,n):
            u = qadd(q,qcols[j]) if rq < 10 else q
            v = badd(b,bcols[j]) if rb < 10 else b
            visit(j+1, mask | (1<<j), u, v, rq+(u is not q), rb+(v is not b))
    visit(0,0,(None,)*10,(0,)*10,0,0)
    return Q,F

def invariants(R):
    n, r = len(R).bit_length()-1, int(R[-1])
    flat = np.ones(len(R), dtype=bool)
    for i in range(n):
        h = 1<<i
        a, b = flat.reshape(-1,2*h), R.reshape(-1,2*h)
        a[:,:h] &= b[:,:h] != b[:,h:]
    L = [np.flatnonzero(flat & (R==k)).astype(np.int32) for k in range(r+1)]
    assert len(L[0]) == len(L[r]) == 1
    flags = [np.ones((1,1), dtype=np.int64)]
    aug = [np.ones((1,1), dtype=np.int64)]
    for k in range(1,r+1):
        U = L[k]
        f = np.ones((len(U), 1<<(k-1)), dtype=np.int64)
        A = np.zeros((len(U), k+1), dtype=np.int64)
        for i in range(k):
            W = L[i]
            C = csr_matrix((U[:,None] & W[None,:]) == W[None,:])
            if i:
                # Flags whose highest interior rank is i.
                f[:,1<<(i-1):1<<i] = C @ flags[i]
            # Independent augmented-polynomial recursion, Proposition 4.6.
            d = k-i
            part = C @ aug[i]
            if d % 2 == 0:
                part = -part
            for j in range(d+1):
                A[:,j:j+i+1] += part
        flags.append(f)
        aug.append(A)
    p = r-1
    beta = flags[r][0].copy()
    for i in range(p):
        h = 1<<i
        a = beta.reshape(-1,2*h)
        a[:,h:] -= a[:,:h]
    assert beta.min() >= 0
    g = [0]*(1+p//2)
    for s in range(1<<(p-1)):
        if not s & (s<<1):
            g[s.bit_count()] += int(beta[((1<<p)-1)^s])
    H = [0]*r
    for j,c in enumerate(g):
        for h in range(p-2*j+1):
            H[j+h] += c*comb(p-2*j,h)
    independent = aug[r][0].copy()
    for i in range(r):
        independent[r-i:] += (-1)**(r-i)*aug[i].sum(axis=0)
    assert list(independent) == H+[0]
    assert g[0] == (-1)**r * sum((-1)**int(s).bit_count() for s in np.flatnonzero(R==r))
    return tuple(g), tuple(H), sum(map(len,L))

z = sp.symbols("z")
def variations(seq):
    seq = [sp.sign(s) for s in seq if s]
    return sum(a != b for a,b in zip(seq,seq[1:]))
rows, polys, sturms = [], {}, {}
for k in range(2,6):
    seen = set()
    for I in combinations(range(10), k):
        if I in seen:
            continue
        orbit = {tuple(sorted(a[i] for i in I)) for a in aut}
        seen.update(orbit)
        D = tuple(N[i] for i in I)
        E = tuple(sorted(B))+D
        Q,F = ranks(E)
        assert Q[-1] == F[-1] == 10 and (Q[1023],F[1023]) == (10,9)
        expected = {sum(1<<i for i,t in enumerate(E) if t in C)
                    for C in copies if C.issubset(E)}
        changed = set(map(int,np.flatnonzero(Q != F)))
        assert changed == expected and all((Q[s],F[s])==(10,9) for s in changed)
        pair = []
        label = ",".join("".join(map(str,t)) for t in D)
        for field,R in (("Q",Q),("F2",F)):
            g,H,nf = invariants(R)
            pair.append((g,nf))
            if g not in polys:
                G = sp.Poly.from_list(g[::-1], gens=z, domain=sp.QQ)
                polys[g] = G
                S = G.sqf_part()
                chain = S.sturm()
                a = variations([(-1)**h.degree()*h.LC() for h in chain])
                b = variations([h.TC() for h in chain])
                sturms[g] = (G.degree(), S.degree(), a, b)
            deg,ds,a,b = sturms[g]
            if a-b != ds or not g[0]:
                print("INSPECT",label,field,"g",g,"H",H,"Sturm",sturms[g],flush=True)
        (q,nq),(f,nb) = pair
        m = len(changed)
        diff = tuple(a-b for a,b in zip(q,f))
        assert all(v%m == 0 for v in diff)
        rows.append((k,len(orbit),label,q,f,m,tuple(v//m for v in diff)))
        print("D",label,"orbit",len(orbit),"changed",m,"flats Q,F2",nq,nb,
              "gamma Q,F2",q,f,flush=True)
    assert len(seen)==comb(10,k)

print("orbits by k",Counter(row[0] for row in rows),
      "labelled D",sum(row[1] for row in rows))
print("distinct g",len(polys),"Sturm signatures",Counter(sturms.values()))
print("normalized field differences",set(row[6] for row in rows))
print("changed bases: orbit counts",Counter(row[5] for row in rows),
      "labelled counts", {m:sum(row[1] for row in rows if row[5]==m)
                         for m in sorted(set(row[5] for row in rows))})

if all(d==ds==a-b==4 and g[0]>0 and g[-1]>0 for g,(d,ds,a,b) in sturms.items()):
    boxes = [[(Fraction(lo),Fraction(hi)) for (lo,hi),mult in
              G.intervals(eps=sp.Rational(1,10**9))] for G in polys.values()]
    cuts = []
    for j in range(3):
        lo,hi = max(v[j][1] for v in boxes), min(v[j+1][0] for v in boxes)
        if not lo < hi:
            print("no certified gap",j,lo,hi)
            break
        dyadic = [-Fraction(2)**t for t in range(-48,49) if lo < -Fraction(2)**t < hi]
        cut = min(dyadic, key=lambda x:max(lo/x,x/hi)) if dyadic else (lo+hi)/2
        cuts.append(cut)
    if len(cuts)==3:
        def scaled(g,x):
            return sum(c*x.numerator**j*x.denominator**(4-j) for j,c in enumerate(g))
        funcs = [lambda g:g[-1]] + [
            (lambda g,j=j,x=x:(-1)**(j+1)*scaled(g,x)) for j,x in enumerate(cuts)
        ] + [lambda g:g[0]]
        minima = [min(fn(g) for g in polys) for fn in funcs]
        assert min(minima)>0
        print("shared cuts",list(map(str,cuts)),"signed integer minima inc. endpoints",minima)
```
