```python
from itertools import product
from math import comb
from fractions import Fraction
from collections import Counter, defaultdict
from functools import lru_cache
import numpy as np
import sympy as sp

def amap(a, i, m):
    return np.moveaxis(np.tensordot(np.array(m, dtype=object), a, axes=(1,i)), 0, i)

def evaluate(a, widths):
    for i,w in enumerate(widths):
        if w > 1:
            a = amap(a, i, [[comb(j,k) for k in range(a.shape[i])] for j in range(w)])
    return a

def diff(a):
    for i,w in enumerate(a.shape):
        if w > 1:
            a = amap(a, i, [[(-1)**((j-k)%2)*comb(j,k) for k in range(w)] for j in range(w)])
    return a

t = sp.symbols("t")
@lru_cache(None)
def sturm(g):
    p = sp.Poly.from_list(g[::-1],t,domain=sp.QQ)
    sq = p.sqf_part()
    seq = sq.sturm()
    def variations(a):
        s = [bool(v>0) for v in a if v]
        return sum(x!=y for x,y in zip(s,s[1:]))
    return (sq.degree(), variations([f.LC()*(-1)**f.degree() for f in seq]),
            variations([f.eval(0) for f in seq]))

def sweep(S, expected):
    b = tuple(s.bit_count() for s in S)
    m = len(b)
    unions = {0}
    for s in S:
        unions |= {u|s for u in unions}
    cons = [(u.bit_count(), tuple(i for i,s in enumerate(S) if s&~u)) for u in unions]
    profiles = list(product(*(range(v+1) for v in b)))
    rank = {p:min(c+sum(p[i] for i in out) for c,out in cons) for p in profiles}
    blocked = {p:tuple(i for i,v in enumerate(p) if v<b[i] and
                       rank[p[:i]+(v+1,)+p[i+1:]] == h) for p,h in rank.items()}
    R = rank[b]
    # q_i < b_i fixes the actual size to q_i; q_i = b_i allows ANY size >= b_i.
    # Cache B^{-1} for each restriction, even those not flat in the largest matroid.
    inv = {}
    chambers, totalrows, activerows = Counter(), Counter(), Counter()
    rows, bases = defaultdict(list), defaultdict(list)
    Dstats, bound, gridratio = defaultdict(Counter), {}, {}
    roothist = Counter()
    for q in profiles:  # every strictly smaller coordinatewise profile is earlier
        h = rank[q]
        shape = tuple(v if z==v else 1 for v,z in zip(b,q)) + (R+1,)
        F = np.zeros(shape,dtype=object)
        sums = {}
        if h == 0:
            F[...,0] = 1
        for p in product(*(range(v+1) for v in q)):
            j = h-rank[p]
            if j == 0 or any(p[i]<q[i] for i in blocked[p]):
                continue
            if j not in sums:
                sums[j] = np.zeros(shape,dtype=object)
            loc = tuple(slice(y,y+1) if z==v and y<v else slice(None)
                        for y,z,v in zip(p,q,b))
            mul = 1
            for y,z,v in zip(p,q,b):
                if z<v:
                    mul *= comb(z,y)
            sums[j][loc] += mul*inv[p]
        for j,V in sums.items():
            for e in range(j+1):
                F[...,e:] -= (-1)**j * V[...,:R+1-e]
        inv[q] = F
        H = F.copy()
        for j,V in sums.items():
            H[...,j:] += (-1)**j * V[...,:R+1-j]
        if h:
            parts = []
            for i in range((h-1)//2+1):
                a = H[...,i].copy()
                parts.append(a)
                for e in range(h-2*i):
                    H[...,i+e] -= comb(h-1-2*i,e)*a
            assert not np.any(H)
            G = np.stack(parts,axis=-1)
        else:
            assert H.flat[0]==1 and not np.any(H[...,1:])
            G = H[...,:1]
        for i,v in enumerate(b):
            if q[i]==v:
                G = amap(G,i,[[comb(v,k-j) if k>=j else 0 for k in range(v)] for j in range(v)])
        d = G.shape[-1]-1
        zero = (0,)*m
        base = tuple(G[zero])
        if q==b:
            assert base == expected, (base,expected)
        active = [tuple(row) for row in G.reshape(-1,d+1) if any(row)]
        chambers[h] += 1
        totalrows[h] += G.size//(d+1)
        activerows[h] += len(active)
        rows[h].extend(active)
        bases[h].append(base)
        if R==6 and d==2:
            widths = tuple(2*w-1 for w in G.shape[:-1])
            E = evaluate(G,widths)
            P,Q = 4*E[...,0]*E[...,2], E[...,1]**2
            cp,cq = diff(P),diff(Q)
            for k in np.ndindex(widths):
                delta = cq[k]-cp[k]
                Dstats[h][(delta>0)-(delta<0)] += 1
                assert cq[k]>=0 and cp[k]>=0 and (cq[k] or not cp[k])
                if cq[k]:
                    a = (Fraction(cp[k],cq[k]),q,k)
                    if h not in bound or a>bound[h]:
                        bound[h] = a
                a = (Fraction(P[k],Q[k]),tuple(z+y for z,y in zip(q,k)),tuple(E[k]))
                if h not in gridratio or a>gridratio[h]:
                    gridratio[h] = a
        if R==9:
            widths = G.shape[:-1]
            E = evaluate(G,widths)
            for k in np.ndindex(widths):
                g = tuple(E[k])
                sd,vl,vr = sturm(g)
                roothist[(h,d,sd,vl,vr)] += 1
                if vl-vr != sd or g[0]<=0:
                    print("STURM EXCEPTION",S,tuple(z+y for z,y in zip(q,k)),g,(sd,vl,vr),flush=True)
                    raise ArithmeticError
    print("S",S,"rank: chambers, total rows, nonzero rows, minimum endpoint of nonzero rows",
          {h:(chambers[h],totalrows[h],activerows[h],min(min(x[0],x[-1]) for x in rows[h]))
           for h in sorted(chambers)},flush=True)
    cuts = {5:(1,),6:(3,),7:(1,7),8:(2,13),9:(1,4,22)}
    for h,ds in cuts.items():
        if h not in rows:
            continue
        d = (h-1)//2
        cert = []
        for j,v in enumerate(ds,1):
            def signed(g):
                return (-1)**(d-j)*sum(c*(-1)**i*v**(d-i) for i,c in enumerate(g))
            z = [signed(g) for g in rows[h]]
            cert.append((v,min(z),min(map(signed,bases[h])),sum(x<0 for x in z),sum(x==0 for x in z)))
        print("rank",h,"cuts (denominator,min signed row,min signed base,#negative,#zero)",cert,flush=True)
    if Dstats:
        print("all quadratic chambers: Newton signs of D",dict(Dstats),
              "global ratio bounds (bound,chamber,index)",bound,
              "attained doubled-grid maxima (ratio,actual sizes,gamma)",gridratio,flush=True)
    if roothist:
        print("whole grid: (rank,degree,squarefree degree,V(-inf),V(0))",dict(sorted(roothist.items())),flush=True)

# The five-class family is exactly the face n_CA=0 of the six-class sweep.
sweep((3,12,48,15,60,51),(5075,151228,270576))
sweep((3,31,227,511),(121395,37058259,626485572,1419735384,261771309))
```
