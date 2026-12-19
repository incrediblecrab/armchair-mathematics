```python
from fractions import Fraction
from functools import lru_cache
from itertools import combinations, product, islice
from math import prod, inf
import sympy as sp

# Inspect the closest outputs of both joint searches. Can their small bags
# be varied independently, and their mutual edges reoptimized, without
# crossing? Use an exact upper certificate independent of the search Gram.
objects = [
    ("unrestricted-3", 3, "1f59f733b34bdac5cd2a9aa762fd8b3b170dffe6fff1d75c",
     [1,75,39,89,1,36,17,30,1,82,69,13,1,9,33,1,14,89,1,119]),
    ("unrestricted-4", 4, "3bfb5f72cac9bffaf6ffdfdefecdfef7f677f65ebdfefec9",
     [24,48,17,13,46,34,16,26,128,51,20,40,85,1,22,1,45,26,13,64]),
    ("partition-hard-3", 3, "2febaf750076ba73bbafba75d58ba3f9dbf9f9dcede2e8f7",
     [31,73,28,118,38,28,161,1,25,165,1,1,98,9,25,51,25,74,7,1]),
    ("partition-hard-4", 4, "2f5babdeeeedddbebffeffe7ff1a76057ffbb7fddbf776fc",
     [20,42,73,1,1,36,143,59,1,42,66,58,37,46,47,92,26,50,69,51])
]

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b

def isclique(G,C):
    return all((G[i]>>j)&1 for i,j in combinations(C,2))

def max_core(G,w,r):
    # Every induced complete r-partite core has a transversal r-clique.
    # With a transversal fixed, each eligible type misses exactly one
    # transversal vertex. Delete conflicts by maximum-weight independent set.
    k = len(w)
    best = (-1,-1)
    for C in combinations(range(k),r):
        if not isclique(G,C):
            continue
        label = {}
        for i in range(k):
            miss = [a for a,j in enumerate(C) if not (G[i]>>j)&1]
            if len(miss) == 1:
                label[i] = miss[0]
        conflict = [0]*k
        for i,j in combinations(label,2):
            if bool((G[i]>>j)&1) != (label[i] != label[j]):
                conflict[i] |= 1<<j
                conflict[j] |= 1<<i
        @lru_cache(None)
        def mwis(s):
            if not s:
                return 0,0
            i = max(bits(s),key=lambda j:(s & conflict[j]).bit_count())
            if not s & conflict[i]:
                return sum(w[j] for j in bits(s)),s
            a = s ^ (1<<i)
            t,u = mwis(a & ~conflict[i])
            return max(mwis(a),(w[i]+t,u|(1<<i)))
        score = mwis(sum(1<<j for j in label))
        mwis.cache_clear()
        if score > best:
            best = score
            parts = [tuple(j for j in bits(score[1]) if label[j]==a) for a in range(r)]
    return best[0],parts

for name,r,mask,w in objects:
    mask = int(mask,16)
    n,k = sum(w),len(w)
    G = [0]*k
    for b,(i,j) in enumerate(combinations(range(k),2)):
        if mask>>b & 1:
            G[i] |= 1<<j
            G[j] |= 1<<i
    assert any(isclique(G,C) for C in combinations(range(k),r))
    assert not any(isclique(G,C) for C in combinations(range(k),r+1))

    P = sp.Matrix(k,k,lambda i,j: w[j]*((G[i]>>j)&1)).charpoly().as_poly()
    roots = [(a,b,m) for ((a,b),m) in P.intervals(eps=sp.Rational(1,10**13)) if b>0]
    assert all(a>0 for a,b,m in roots)
    norm = sp.Rational(r*r,n*n*(r-1)**2)
    lo = norm*sum(m*a*a for a,b,m in roots)
    hi = norm*sum(m*b*b for a,b,m in roots)
    print(name,"positive eigenvalues with multiplicity",sum(m for a,b,m in roots),
          "R enclosure in units 1e-12",sp.floor(lo*10**12),sp.ceiling(hi*10**12))

    mass,parts = max_core(G,w,r)
    core = set().union(*parts)
    out = sorted(set(range(k))-core)
    choices = [[c for c,V in enumerate(parts) if all(not (G[j]>>v)&1 for v in V)]
               for j in out]
    assert all(choices)
    print("maximum induced complete multipartite core, mass",mass,"/",n,
          "parts",parts,"outside",out)
    # For any assignment of outside types to entirely missed core parts,
    # use the PSD Gram Y_ij = [same assigned color]-1/r. With X the total
    # weight of missing cross-color pairs and I the weight of monochromatic
    # edges, the squared-distance upper bound gives
    # n^2(1-1/r)^2 - s+ >= 2*((r-2)*X-(3*r-2)*I)/r.
    # Every core-core pair contributes zero to this margin; increasing any
    # core bag only increases X. For the outside box 0 <= u_j <= q*w_j,
    # the margin is multiaffine, so its minimum is attained at a box corner.
    # At corner S it is q*lin(S)-q^2*den(S), before the common factor 2/r.
    b = len(out)
    total = prod(map(len,choices))
    limit = min(total,max(1,3000000//(1<<b)))
    best = None
    for colors in islice(product(*choices),limit):
        linear = [(r-2)*w[j]*sum(w[v] for c,V in enumerate(parts) if c!=colors[h]
                                  for v in V if not (G[j]>>v)&1)
                  for h,j in enumerate(out)]
        actual = [[0]*b for _ in out]
        robust = [[0]*b for _ in out]
        for h,l in combinations(range(b),2):
            i,j = out[h],out[l]
            edge = (G[i]>>j)&1
            pair = w[i]*w[j]
            if colors[h] == colors[l]:
                actual[h][l] = actual[l][h] = (3*r-2)*edge*pair
                # A same-color edge is impossible if its endpoints share
                # a neighbor in every other core part.
                blocked = all(any((G[i]&G[j])>>v & 1 for v in V)
                              for c,V in enumerate(parts) if c!=colors[h])
                assert not (blocked and edge)
                robust[h][l] = robust[l][h] = 0 if blocked else (3*r-2)*pair
            else:
                actual[h][l] = actual[l][h] = -(r-2)*(1-edge)*pair
                # Worst case for this upper certificate: every cross edge present.
        def box(D):
            a,z = [0]*(1<<b),[0]*(1<<b)
            q,limiting = inf,0
            for S in range(1,1<<b):
                bit = S & -S
                h = bit.bit_length()-1
                T = S^bit
                a[S] = a[T]+linear[h]
                z[S] = z[T]+sum(D[h][j] for j in bits(T))
                if z[S]>0 and (q==inf or a[S]*q.denominator < z[S]*q.numerator):
                    q,limiting = Fraction(a[S],z[S]),S
            return q,limiting,a[-1]-z[-1]
        qr,sr,mr = box(robust)
        qa,sa,ma = box(actual)
        result = qr,qa,mr,ma,colors,sr,sa
        if best is None or result[:4]>best[:4]:
            best = result
    qr,qa,mr,ma,colors,sr,sa = best
    print("color extensions examined",limit,"/",total,"chosen colors",colors)
    print("independent outside-weight inflation q: fixed edges",qa,
          "arbitrary outside edges respecting clique budget",qr,
          "robust limiting corner",[out[h] for h in bits(sr)])
    print("certified lower bound on n^2(1-1/r)^2-s+ at original weights:",
          "fixed edges",Fraction(2*ma,r),"arbitrary outside edges",Fraction(2*mr,r),
          flush=True)
```
