```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np
import sympy as sp

facets = "123 124 135 146 156 236 245 256 345 346".split()
missing = sorted({"".join(c) for c in combinations("123456", 3)} - set(facets))
cone = "127 237 347 147 137 247".split()
z = sp.Symbol("z")

def rebuild():
    N = 1 << 17
    size = np.fromiter((i.bit_count() for i in range(N)), np.int8, count=N)
    omit = np.array(list(combinations(range(17), 4)))
    masks = (N-1) ^ (1 << omit).sum(axis=1)
    perms = [(p, (-1)**sum(p[i] > p[j] for i,j in combinations(range(4),2)))
             for p in permutations(range(4))]

    def gamma(r):
        n = len(r).bit_length()-1
        assert r[-1] == 13
        flat = np.ones(len(r),dtype=bool)
        core = np.zeros(len(r),dtype=np.int32)
        for i in range(n):
            k = 1<<i
            a,b = r.reshape(-1,2,k).transpose(1,0,2)
            eq = a == b
            flat.reshape(-1,2,k)[:,0,:] &= ~eq
            core.reshape(-1,2,k)[:,1,:] |= k*eq.astype(np.int32)
        fs = np.flatnonzero(flat)
        _,first,ids = np.unique(32*core[fs]+size[fs],return_index=True,return_inverse=True)
        rep = fs[first]
        rr = r[rep]
        label = np.full(len(r),-1,dtype=np.int32)
        label[fs] = ids
        cube = label.reshape((2,)*n)
        flags = {}
        for t in np.argsort(rr):
            d = int(rr[t])
            f = np.zeros(1<<max(0,d-1),dtype=np.int64)
            f[0] = 1
            if d:
                sel = tuple(slice(None) if int(rep[t]) & (1<<i) else 0
                            for i in reversed(range(n)))
                cnt = np.bincount(cube[sel].ravel()+1,minlength=len(rep)+1)[1:]
                assert cnt[t] == 1
                cnt[t] = 0
                for u in np.flatnonzero(cnt):
                    s = int(rr[u])
                    if s:
                        b = 1<<(s-1)
                        f[b:2*b] += int(cnt[u])*flags[u]
            flags[t] = f
        h = flags[label[-1]].copy()
        for i in range(12):
            a,b = h.reshape(-1,2,1<<i).transpose(1,0,2)
            b -= a
        g = [0]*7
        for s in range(1<<11):
            if not s & (s<<1):
                g[s.bit_count()] += int(h[4095^s])
        return tuple(g)

    out = {}
    for extra in missing:
        ts = facets + [extra] + cone
        edges = sorted({e for t in ts for e in combinations(t,2) if "1" not in e})
        A = sp.zeros(13,17)
        for j,(a,b,c) in enumerate(ts):
            for e,v in [((b,c),1),((a,c),-1),((a,b),1)]:
                if e in edges:
                    A[edges.index(e),j] = v
        B,piv = [],{}
        for j in range(17):
            v = sum((int(A[i,j])%2)<<i for i in range(13))
            while v and v.bit_length() in piv:
                v ^= piv[v.bit_length()]
            if v:
                B.append(j)
                piv[v.bit_length()] = v
        J = sorted(set(range(17))-set(B))
        AB = A[:,B]
        scale = abs(AB.det())
        assert len(B)==13 and scale%2
        T = -scale*AB.inv()*A[:,J]
        D = sp.zeros(17,4)
        for i,j in enumerate(B):
            D[j,:] = T[i,:]
        for i,j in enumerate(J):
            D[j,i] = scale
        assert A*D == sp.zeros(13,4) and all(v.is_Integer for v in D)
        assert 24*max(abs(int(v)) for v in D)**4 < 2**63
        M = np.array(D.tolist(),dtype=np.int64)[omit]
        dets = sum(sign*M[:,range(4),p].prod(axis=1) for p,sign in perms)
        for name,which in [("Q",dets!=0),("F2",dets%2!=0)]:
            ind = np.zeros(N,dtype=bool)
            ind[masks[which]] = True
            for i in range(17):
                a,b = ind.reshape(-1,2,1<<i).transpose(1,0,2)
                a |= b
            r = np.where(ind,size,np.int8(0))
            for i in range(17):
                a,b = r.reshape(-1,2,1<<i).transpose(1,0,2)
                np.maximum(a,b,out=b)
            k = 1<<15
            for ch,sub in enumerate((r[:k],r[:2*k],np.r_[r[:k],r[2*k:3*k]],r)):
                out[extra,ch,name] = gamma(sub)
    return out

if "rows" in globals() and len(rows)==80:
    gs = {key:val[0] for key,val in rows.items()}
else:
    gs = rebuild()
assert len(gs)==80 and len(set(gs.values()))==24
assert gs["125",0,"Q"] == (65,434157,62359159,1310322752,6099666345,6057711950,616973579)

intervals = {}
for g in set(gs.values()):
    P = sp.Poly.from_list(list(reversed(g)),z)
    S = P.exquo(P.gcd(P.diff()))
    assert P.degree()==S.degree()==6
    roots = S.intervals(eps=sp.Rational(1,2**60))
    assert len(roots)==6 and all(m==1 and b<0 for (a,b),m in roots)
    intervals[g] = [ab for ab,m in roots]

cuts = []
for i in range(5):
    lo = max(I[i][1] for I in intervals.values())
    hi = min(I[i+1][0] for I in intervals.values())
    print("gap",i+1,"certified inner bounds",lo,hi)
    if lo < hi:
        dyadic = [-sp.Integer(2)**k for k in range(-60,16) if lo < -sp.Integer(2)**k < hi]
        cuts.append(max(dyadic,key=lambda q:min(lo/q,q/hi)) if dyadic else (lo+hi)/2)

if len(cuts)==5:
    print("common cuts, left to right:", cuts)
    for i,q in enumerate(cuts):
        a,b = map(int,q.as_numer_denom())
        values = {key:(-1)**(i+1)*sum(c*a**j*b**(6-j) for j,c in enumerate(g))
                  for key,g in gs.items()}
        assert min(values.values())>0
        print("cut",q,"minimum signed b^6 G(a/b)",min(values.values()),
              "attained at",min(values,key=values.get))

moves = Counter()
for extra in missing:
    for ch in range(4):
        Q = intervals[gs[extra,ch,"Q"]]
        B = intervals[gs[extra,ch,"F2"]]
        moves["".join(">" if u>y else "<" if v<x else "?"
                      for (u,v),(x,y) in zip(Q,B))] += 1
print("Q root versus corresponding F2 root, left to right:",dict(moves))
print("distinct G by field:",{f:len({g for (a,c,t),g in gs.items() if t==f}) for f in ("F2","Q")})
```
