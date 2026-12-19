```python
from itertools import combinations, product
from math import comb
from collections import Counter

G = range(4)  # gain and vertex addition are XOR; u = 1
pairs = list(combinations(G, 2))
edge = {(i,j,g): 1 << (4 + 4*k + g)
        for k,(i,j) in enumerate(pairs) for g in G}
E = (1 << 28) - 1

def balanced(S, f):
    return sum(edge[i,j,f[i]^f[j]] for i,j in combinations(S, 2))

def balanced_masks(S):
    for values in product(G, repeat=len(S)-1):
        yield balanced(S, dict(zip(S, (0,)+values)))

def zero_block(S):
    return (sum(1 << i for i in S)
            + sum(edge[i,j,g] for i,j in combinations(S,2) for g in G))

def sub(X,Y):
    return X & Y == X

lines, planes = set(), set()
for S in pairs:
    T = tuple(i for i in G if i not in S)
    lines.add(zero_block(S))
    for t in balanced_masks(T):
        planes.add(zero_block(S) | t)
        for s in balanced_masks(S):
            lines.add(s | t)
for i in G:
    T = tuple(j for j in G if j != i)
    planes.add(zero_block(T))
    for t in balanced_masks(T):
        lines.add(t)
        planes.add((1 << i) | t)
    for j,k in combinations(T,2):
        for g in G:
            lines.add((1 << i) | edge[j,k,g])
planes.update(balanced_masks(tuple(G)))
lines, planes = sorted(lines), sorted(planes)
points = [1 << i for i in range(28)]
assert (len(lines),len(planes)) == (166,156)
assert sum(comb(L.bit_count(),2) for L in lines) == comb(28,2)

gain = {sum(edge[i,j,g] for i,j in pairs if i^j == d): g
        for d in (1,2,3) for g in G}
rankA = {}
for p,q in product(G, repeat=2):
    f = (0,p,q,p^q)
    rankA[balanced(tuple(G), f)] = {1:0,2:1,4:2}[len(set(f))]
assert gain.keys() <= set(lines) and rankA.keys() <= set(planes)
multiplicity = tuple(sum(k == t for k in rankA.values()) for t in range(3))
assert multiplicity == (1,9,6)

inplane = {H:[L for L in gain if sub(L,H)] for H in planes}
above = {L:[H for H in planes if sub(L,H)] for L in lines}
assert all(len(inplane[H]) == 3 if H in rankA else len(inplane[H]) <= 1
           for H in planes)
for L, hs in above.items():
    assert sum((H^L).bit_count() for H in hs) == 28-L.bit_count()
    assert all(H & K == L for H,K in combinations(hs,2))

def empty_witness(a,c0,cu,co,h0,h1,h2):
    # s_g is twice the common mass per edge of gain g. Average over
    # vertex permutations and gain automorphisms fixing u. Joint mass is
    # unnecessary: each positive unmarked demand is supplied by its matching.
    # Need s_g>=c_g, 3s0>=h0, s0+2su,s0+2so>=h1,
    # su+2so>=h2, and 3(s0+su+2so)<=a.
    # Eliminate su,so: the following are exactly the bounds on X=3s0.
    X = max(3*c0, h0, 9*h1-2*a)
    if 3*(cu+h1)>a or X>min(a-3*h2,a-3*cu-6*co,2*a-3*h1-12*co):
        return None
    Z = max(6*co,3*h1-X)
    Y = 2*a-2*X-2*Z
    return (2*X,Y,Z,Z)  # edge masses multiplied by 12

def verify_minimizer(a,h,c,b,wg):
    # Construct and check every strict flat-interval witness in integers
    # scaled by 12. Concatenation gives Definition 1.1 for every flag.
    levels = [[0],points,lines,planes,[E]]
    flats = sum(levels,[])
    z = {F:0 for F in flats}
    z.update(c); z.update(b); z[E]=a
    wr = [0]*4 + [wg[g] for i,j in pairs for g in G]
    for j in range(1,5):
        for B in levels[j]:
            below = [F for lev in levels[:j] for F in lev if sub(F,B)]
            for P in below:
                w = [0]*28
                def add(mask, n):
                    assert mask and n >= 0
                    w[(mask & -mask).bit_length()-1] += n
                if B != E:
                    # On a proper top, all heights are a nonnegative sum
                    # of matching indicators, plus a residual at the top.
                    ss = [L for L in gain if sub(L,B)]
                    for L in ss:
                        if not sub(L,P):
                            add(L & ~P, 12*c[L])
                    add(B & ~P, 12*(z[B]-sum(c[L] for L in ss)))
                elif P == 0 or P in points:
                    w = wr.copy()
                    if P and w[P.bit_length()-1]:
                        L, = (L for L in gain if sub(P,L))
                        add(L^P,w[P.bit_length()-1])
                        w[P.bit_length()-1]=0
                elif P in c:
                    for H in above[P]:
                        add(H^P, 12*(z[H]-z[P]))
                    add(E^P,12*(a-z[P])-sum(w))
                else:
                    add(E^P,12*(a-z[P]))
                assert all(not t or ((B & ~P) >> i) & 1 for i,t in enumerate(w))
                assert sum(w) == 12*(z[B]-z[P])
                for F in below:
                    if F != P and sub(P,F):
                        assert sum(w[i] for i in range(28) if F >> i & 1) >= 12*(z[F]-z[P])

print("profile | #big-nef | min (Q,V,a,h0,h1,h2) | negative V>0 counts (raw,proper+line cuts,nef)")
for c0,cu,co in product(range(4), range(2), range(2)):
    cg = (c0,cu,co,co)
    c = {L:(cg[gain[L]] if L in gain else 0) for L in lines}
    need = {H:sum(c[L] for L in inplane[H]) for H in planes}
    # An unmarked plane contains at most one matching: its necessary
    # minimum is attained by the corresponding single indicator.
    base = {H:need[H] for H in planes if H not in rankA}
    lower = tuple(max(need[H] for H in rankA if rankA[H]==t) for t in range(3))
    data = []
    cuts = set()
    for L in lines:
        hs = above[L]
        k = len(hs)
        bfix = sum(base.get(H,0) for H in hs)
        n = tuple(sum(rankA.get(H)==t for H in hs) for t in range(3))
        cuts.add((bfix-(k-1)*c[L],*n))
        if c[L]:
            data.append((c[L],k-1,bfix,*n))
    uV = sum(b**3 for b in base.values())
    uQ = sum(comb(b,3) for b in base.values())
    rawneg = localneg = nefneg = count = 0
    best = None
    for a in range(5,13):
        for h in product(range(a+1), repeat=3):
            h0,h1,h2=h
            V = a**3-uV-sum(n*b**3 for n,b in zip(multiplicity,h))
            Q = comb(a-1,3)-uQ-sum(n*comb(b,3) for n,b in zip(multiplicity,h))
            for m,k1,f,n0,n1,n2 in data:
                B = f+n0*h0+n1*h1+n2*h2
                V -= 3*(a-B)*m*m+2*k1*m**3
                Q += (1-a+B)*comb(m,2)-2*k1*comb(m+1,3)
            if V<=0:
                continue
            rawneg += Q<0
            if any(x<y for x,y in zip(h,lower)):
                continue
            if any(f+n0*h0+n1*h1+n2*h2>a for f,n0,n1,n2 in cuts):
                continue
            localneg += Q<0
            wg = empty_witness(a,c0,cu,co,*h)
            if wg is None:
                continue
            # For [p,E], move p's mass to its mate. Every demanding
            # marked plane through p contains its mate; a demanding
            # unmarked plane still has the mass of its entire matching.
            count += 1
            nefneg += Q<0
            candidate = (Q,V,a,*h)
            if best is None or candidate<best:
                best = candidate
    if best is not None:
        Q,V,a,*h = best
        b = {**base, **{H:h[t] for H,t in rankA.items()}}
        verify_minimizer(a,h,c,b,empty_witness(a,c0,cu,co,*h))
    print((c0,cu,co), count, best, (rawneg,localneg,nefneg), flush=True)
```
