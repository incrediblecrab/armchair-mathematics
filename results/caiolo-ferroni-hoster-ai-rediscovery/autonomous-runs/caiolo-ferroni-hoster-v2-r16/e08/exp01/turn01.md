```python
from math import comb
from itertools import combinations, combinations_with_replacement
from functools import cache
from fractions import Fraction
from collections import Counter

def gamma(h):
    h = list(h)
    d = len(h) - 1
    g = []
    for j in range(d // 2 + 1):
        a = h[j]
        g.append(a)
        for k in range(d - 2*j + 1):
            h[j+k] -= a * comb(d-2*j, k)
    assert not any(h)
    return tuple(g)

def subtract_D(h, p, gap, multiplicity):
    m = multiplicity * (-1)**gap
    for j, a in enumerate(p):
        for k in range(j, j+gap+1):
            h[k] -= m*a

@cache
def one(r, n, c, s):
    # Proper flats of trunc_r(U_{c,s} + Boolean_{n-s}).
    # (c,s)=(0,0) gives uniform.
    states = sorted(((min(a,c)+b, a, b)
                     for a in (*range(c), s)
                     for b in range(min(n-s, r-1-min(a,c))+1)), reverse=True)
    solved = []
    for level, a, b in states:
        d = r-level
        h = [(-1)**(d-1)] * d  # U_d - D_d, accounting for the top flat
        for L, A, B, p in solved:
            if A >= a and B >= b:
                assert L > level
                subtract_D(h, p, L-level, comb(s-a, A-a)*comb(n-s-b, B-b))
        solved.append((level, a, b, h))
    assert solved[-1][:3] == (0,0,0)
    return gamma(solved[-1][3])

def direct(r, n, blocks):
    # Independent check: reconstruct bases, not orbit types or cap corrections.
    E = (1 << n)-1
    ext = {}
    nb = 0
    for J in combinations(range(n), r):
        B = sum(1 << i for i in J)
        if any((B & X).bit_count() > c for c,X in blocks):
            continue
        nb += 1
        I = B
        while True:
            ext[I] = ext.get(I, 0) | B
            if I == 0:
                break
            I = (I-1) & B
    assert nb
    flats = {}
    for I, movable in ext.items():
        F = (E ^ movable) | I
        assert flats.setdefault(F, I.bit_count()) == I.bit_count()
    assert flats.pop(E) == r
    H = {F: [(-1)**(r-q-1)]*(r-q) for F,q in flats.items()}
    for G in sorted(flats, key=flats.get, reverse=True):
        if not G:
            continue
        if (1 << G.bit_count()) <= len(flats):
            F = G
            while F:
                F = (F-1) & G
                if F in flats:
                    subtract_D(H[F], H[G], flats[G]-flats[F], 1)
        else:
            for F in flats:
                if F != G and F & G == F:
                    subtract_D(H[F], H[G], flats[G]-flats[F], 1)
    return nb, len(flats)+1, tuple(H[0]), gamma(H[0])

@cache
def patterns(a,b,c):
    # Pair-only cells u,v,w and triple cell h; maximize saved ground elements first.
    return sorted(((u+v+w+2*h,u,v,w,h)
                   for h in range(min(a,b,c)+1)
                   for u in range(a-h+1)
                   for v in range(b-h+1)
                   for w in range(c-h+1)), reverse=True)

def venn(r,n,T):
    # Cell index is a block-membership bit mask. One witness per size/cap tuple.
    if len(T) == 1:
        s = T[0][1]
        return n-s,s
    (c,s),(d,t) = T[:2]
    a = c+d-r
    if a < 0:
        return
    if len(T) == 2:
        if s+t-a <= n:
            return n-s-t+a,s-a,t-a,a
        return
    e,z = T[2]
    b,k = c+e-r,d+e-r
    if min(b,k) < 0:
        return
    for saved,u,v,w,h in patterns(a,b,k):
        outside = n-s-t-z+saved
        if outside < 0:
            return
        i,j,l = s-u-v-h,t-u-w-h,z-v-w-h
        if min(i,j,l) >= 0:
            return outside,i,j,u,l,v,w,h

def blocks_from_cells(T,V):
    masks = [0]*len(T)
    offset = 0
    for cell,size in enumerate(V):
        points = ((1 << size)-1) << offset
        for j in range(len(T)):
            if cell & (1 << j):
                masks[j] |= points
        offset += size
    return tuple((T[j][0],X) for j,X in enumerate(masks))

def variations(values):
    z = [a > 0 for a in values if a]
    return sum(a != b for a,b in zip(z,z[1:]))

def sturm3(g):
    a,b,c,d = g
    assert min(g) > 0
    seq = [(3,d,a),(2,3*d,b)]
    u,v = 2*(c*c-3*b*d), b*c-9*a*d
    if u:
        seq.append((1,u,v))
        w = -(3*d*v*v - 2*c*u*v + b*u*u)
        if w:
            seq.append((0,w,w))
    elif v:
        seq.append((0,v,v))
    left = variations([(-1)**k*p for k,p,q in seq])
    right = variations([q for k,p,q in seq])
    return left-right, 3-seq[-1][0]

assert one(3,4,0,0) == (3,5)
for r,last in ((5,26),(7,19),(8,19)):
    counts = Counter()
    root_counts = Counter()
    best = {}
    raw = None
    checked = False
    for n in range(r+1,last+1):
        base = one(r,n,0,0)
        types = [(c,s) for c in range(2,r) for s in range(c+1,n-r+c+1)]
        delta = {T: tuple(y-x for x,y in zip(base,one(r,n,*T))) for T in types}
        for k in (1,2,3):
            for T in combinations_with_replacement(types,k):
                V = venn(r,n,T)
                if V is None:
                    continue
                g = tuple(map(sum,zip(base,*(delta[t] for t in T))))
                counts[k] += 1
                if r == 5:
                    a,b,c = g
                    disc = b*b-4*a*c
                    num,den = b*b,4*a*c
                    ok = min(g)>0 and disc>=0
                    if raw is None or disc < raw[0]:
                        raw = (disc,n,T,V,g)
                else:
                    nr,sqdegree = sturm3(g)
                    root_counts[nr,sqdegree] += 1
                    ok = nr == sqdegree
                    a,b,c,d = g
                    num = b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d
                    den = b*b*c*c
                if k not in best or num*best[k][1] < best[k][0]*den:
                    best[k] = (num,den,n,T,V,g)
                crosscheck = k==3 and len(set(t[0] for t in T))==3 and not checked
                if not ok or crosscheck:
                    blocks = blocks_from_cells(T,V)
                    result = direct(r,n,blocks)
                    print("direct",r,n,"(cap,mask)",blocks,
                          "(bases,flats,H,gamma)",result,flush=True)
                    assert result[-1] == g
                    if not ok:
                        print("FAILURE",r,n,T,V,g,flush=True)
                        raise SystemExit
                    checked = True
    print("rank",r,"n through",last,"realizable size/cap tuples",dict(counts),
          "cubic (negative roots,square-free degree)",dict(root_counts),flush=True)
    if raw:
        print("minimum raw quadratic discriminant",raw)
    for k,(num,den,n,T,V,g) in best.items():
        print("minimum",("B²/(4AC)" if r==5 else "disc/(B²C²)"),
              "blocks",k,Fraction(num,den),"n,types,cells,gamma",n,T,V,g,flush=True)
```
