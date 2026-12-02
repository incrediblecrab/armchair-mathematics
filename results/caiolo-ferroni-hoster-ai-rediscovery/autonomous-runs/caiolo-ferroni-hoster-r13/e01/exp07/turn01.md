```python
from itertools import product
from functools import cache
from math import comb

def gamma_rows(top, q):
    # Row j multiplies binom(n,j); the truncated top always has rank r.
    r = sum(top)
    @cache
    def gauss(a, b):
        if not 0 <= b <= a:
            return 0
        if b == 0 or b == a:
            return 1
        return gauss(a-1, b-1) + q**b * gauss(a-1, b)

    @cache
    def sub(U, V):
        if any(b > a for a, b in zip(U, V)):
            return 0
        if len(U) == 1:
            return gauss(U[0], V[0])
        k,a,b = U
        l,c,d = V
        return gauss(k,l)*gauss(a,c)*gauss(b,d)*q**((k-l)*(c+d))

    types = sorted((sum(U)+j, U, j)
                   for U in product(*(range(a+1) for a in top))
                   for j in range(r-sum(U)))
    F = {}
    H = [[0]*r for _ in range(r)]
    for t,U,j in types:
        f = [0]*(t+1) if t else [1]
        # Proposition 4.6, bottom to this proper flat.
        for (s,V,h), g in F.items():
            if s >= t or h > j:
                continue
            d = t-s
            m = (-1)**(d+1)*sub(U,V)*comb(j,h)
            if m:
                for i,z in enumerate(g):
                    for e in range(d+1):
                        f[i+e] += m*z
        F[t,U,j] = f
        # Combine Propositions 4.6 and 4.7 at the truncated top:
        # its contribution per proper flat is (-1)^(d+1) [d]_x F.
        d = r-t
        m = (-1)**(d+1)*sub(top,U)
        for i,z in enumerate(f):
            for e in range(d):
                H[j][i+e] += m*z

    rows = []
    for h in H:
        assert h == h[::-1]
        v = h.copy()
        g = []
        for i in range((r-1)//2+1):
            z = v[i]
            g.append(z)
            for e in range(r-2*i):
                v[i+e] -= z*comb(r-1-2*i,e)
        assert not any(v)
        rows.append(g)
    return rows

def at(rows,n):
    return tuple(sum(comb(n,j)*row[i] for j,row in enumerate(rows) if j<=n)
                 for i in range(len(rows[0])))

def disc(g):
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    a,b,c,d = g
    return b*b*c*c-4*a*c**3-4*d*b**3-27*a*a*d*d+18*a*b*c*d

def differences(v):
    out = []
    while v:
        out.append(v[0])
        v = [b-a for a,b in zip(v,v[1:])]
    return out

for top in [(7,), (2,2,2)]:
    r = sum(top)
    power = 4 if r == 7 else 2
    dn = power*(r-1)
    # Each old flag embeds into the ambient vector-space lattice; for fixed n
    # its count is polynomial in q and O(q^binom(r,2)), by full-flag refinement.
    dq = power*comb(r,2)
    table = []
    hits = []
    fixed_q_certified = []
    for q in range(2, dq+4):
        rows = gamma_rows(top,q)
        if q == 2:
            for n in (0,1,2**(r//2)):
                g = at(rows,n)
                print("sample",top,q,n,"gamma ascending",g,"disc",disc(g))
        vals = [disc(at(rows,n)) for n in range(dn+2)]
        nd = differences(vals)
        assert nd.pop() == 0
        table.append(nd)
        if min(nd)>=0 and nd[0]>0:
            fixed_q_certified.append(q)
        probes = set(range(dn+1))
        for k in range(1,r):
            for a,b in [(1,4),(1,2),(1,1),(2,1),(4,1)]:
                probes.update(max(0,a*q**k//b+i) for i in (-1,0,1))
        for n in sorted(probes):
            g = at(rows,n)
            D = disc(g)
            if D < 0:
                hits.append((q,n,g,D))
                break
    mixed = {}
    for j,col in enumerate(zip(*table)):
        x = differences(list(col))
        assert x.pop() == 0
        for i,z in enumerate(x):
            mixed[i,j] = z
    neg = [(i,j,z) for (i,j),z in mixed.items() if z<0]
    pos = sum(z>0 for z in mixed.values())
    print("family",top,"bounds (q,n)",(dq,dn),
          "mixed Newton signs (+,0,-)",(pos,len(mixed)-pos-len(neg),len(neg)),
          "D(2,0)",mixed[0,0],"first negative differences",neg[:3])
    print("all-n fixed-q certificates:",len(fixed_q_certified),"of",len(table),
          "exceptions:", sorted(set(range(2,dq+4))-set(fixed_q_certified)))
    print("negative-discriminant candidates:",hits[:3])
```
