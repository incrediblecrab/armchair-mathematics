```python
from collections import Counter
from itertools import product
from math import gcd
import sympy as S

# Exhaust the independent max-log-Y fan in rank four. Start with the 16
# pointed orthants, split on every actual mutation form, then glue facets.
def exhaustive(p, q, h, h1):
    G = S.kronecker_product(S.Matrix([[0,p],[1,0]]), S.eye(2))
    F = S.kronecker_product(S.eye(2), S.Matrix([[0,q],[1,0]]))
    d = (1,q,p,p*q)
    blocks = ((0,3),(1,2))
    word = [k for t in range(2*(h+h1)) for k in blocks[t%2]]
    nbr = {s:[[(j,int(M[k,j])) for j in range(4) if M[k,j]] for k in range(4)]
           for s,M in ((1,G),(-1,F))}
    I = tuple(tuple(int(i==j) for j in range(4)) for i in range(4))
    open_faces, patterns, level_counts = {}, set(), set()
    switches = Counter()
    cells = artificial = 0

    def dot(a,b):
        return sum(x*y for x,y in zip(a,b))

    def facet_normal(rs):
        a,b,c = rs[:3]
        def det(i,j,k):
            return (a[i]*(b[j]*c[k]-b[k]*c[j]) - a[j]*(b[i]*c[k]-b[k]*c[i])
                    + a[k]*(b[i]*c[j]-b[j]*c[i]))
        z = (det(1,2,3),-det(0,2,3),det(0,1,3),-det(0,1,2))
        g = gcd(*z)
        assert g and all(dot(z,r)==0 for r in rs)
        return tuple(v//g for v in z)

    def finish(rays,C,bits):
        nonlocal cells, artificial
        assert C==I
        cells += 1
        patterns.add(bits)
        levels = sorted(set(d))
        count = tuple(sum((bits>>e)&1 for e,k in enumerate(word) if d[k]==a) for a in levels)
        level_counts.add(count)
        assert count==tuple(h*d.count(a) for a in levels)
        # Three distinct extreme rays of a pointed cone are independent.
        # Thus a supporting constraint containing >=3 rays is a facet in R^4.
        incidences = {}
        for r,mask in rays:
            while mask:
                b = mask & -mask
                incidences.setdefault(b,[]).append(r)
                mask ^= b
        faces = {tuple(sorted(rs)) for rs in incidences.values() if len(rs)>=3}
        for face in faces:
            if face not in open_faces:
                open_faces[face] = bits
                continue
            other = open_faces.pop(face)
            diff = other ^ bits
            if not diff:
                artificial += 1
                continue
            normal = facet_normal(face)
            a = gcd(*(di*x for di,x in zip(d,normal)))
            assert all(d[k]==a for e,k in enumerate(word) if (diff>>e)&1)
            gain,loss = (bits & diff).bit_count(), (other & diff).bit_count()
            assert gain==loss
            switches[a,gain,loss] += 1

    def run(e,rays,C,bits):
        if e==len(word):
            return finish(rays,C,bits)
        k = word[e]
        c = C[k]
        assert gcd(*c)==1 and gcd(*(di*v for di,v in zip(d,c)))==d[k]
        vals = [dot(c,r) for r,m in rays]
        plus,minus = max(vals)>0,min(vals)<0
        assert plus or minus
        def step(s,rr):
            R=list(C)
            R[k]=tuple(-v for v in c)
            for j,m in nbr[s][k]:
                R[j]=tuple(a+m*b for a,b in zip(C[j],c))
            run(e+1,rr,tuple(R),bits | ((s>0)<<e))
        if not (plus and minus):
            return step(1 if plus else -1,rays)
        newbit = 1<<(4+e)
        pos = [i for i,v in enumerate(vals) if v>0]
        neg = [i for i,v in enumerate(vals) if v<0]
        cut = [(r,m|newbit) for (r,m),v in zip(rays,vals) if v==0]
        for i in pos:
            for j in neg:
                r,mi = rays[i]
                u,mj = rays[j]
                common = mi & mj
                # A pair spans a 2-face iff no third extreme ray lies in
                # the intersection of its incident supporting hyperplanes.
                if any(v!=i and v!=j and (m & common)==common for v,(_,m) in enumerate(rays)):
                    continue
                z=tuple(vals[i]*b-vals[j]*a for a,b in zip(r,u))
                g=gcd(*z)
                cut.append((tuple(v//g for v in z),common|newbit))
        assert cut
        step(1,[rays[i] for i in pos]+cut)
        step(-1,[rays[i] for i in neg]+cut)

    for orth in product((-1,1), repeat=4):
        rays = [(tuple(orth[i]*v for v in I[i]),15^(1<<i)) for i in range(4)]
        run(0,rays,I,0)
    assert not open_faces
    print("Cartesian valued edges",p,q,"(h,h')",(h,h1),"rank(B)",(G-F).rank(),
          "strict sign chambers",len(patterns),"orthant-refined cells",cells,flush=True)
    print("  adjacent refined facets: artificial",artificial,
          "genuine by (d,reds gained,reds lost)",sorted(switches.items()),flush=True)
    print("  red subtotals on EVERY chamber, levels",sorted(set(d)),":",sorted(level_counts),
          "full independent tropical monodromy I on all cells",flush=True)

exhaustive(2,3,4,6)  # B2 x G2, four different symmetrizer values
exhaustive(3,1,6,3)  # G2 x A2, unequal Coxeter parities
exhaustive(2,2,4,4)  # B2 x B2, the T-gap image is a proper subspace
```
