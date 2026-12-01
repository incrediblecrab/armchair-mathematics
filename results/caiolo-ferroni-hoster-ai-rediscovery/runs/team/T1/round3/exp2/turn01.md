```python
from itertools import combinations, permutations
from collections import Counter
from math import comb
import numpy as np
import sympy as sp

facets = "123 124 135 146 156 236 245 256 345 346".split()
missing = sorted({"".join(c) for c in combinations("123456", 3)} - set(facets))
cone = "127 237 347 147 137 247".split()
nmax = 17
N = 1 << nmax
size = np.fromiter((i.bit_count() for i in range(N)), np.int8, count=N)
omit = np.array(list(combinations(range(17), 4)))
bmasks = (N-1) ^ (1 << omit).sum(axis=1)
perms = [(p, (-1)**sum(p[i] > p[j] for i,j in combinations(range(4),2)))
         for p in permutations(range(4))]
z = sp.Symbol("z")

def determinants(extra):
    ts = facets + [extra] + cone
    # Delete the six rows of the spanning tree centered at vertex 1.
    edges = sorted({e for t in ts for e in combinations(t,2) if "1" not in e})
    assert len(edges) == 13
    A = sp.zeros(13,17)
    for j,(a,b,c) in enumerate(ts):
        for e,v in [((b,c),1), ((a,c),-1), ((a,b),1)]:
            if e in edges:
                A[edges.index(e),j] = v
    piv, B = {}, []
    for j in range(17):
        v = sum((int(A[i,j]) % 2) << i for i in range(13))
        while v and v.bit_length() in piv:
            v ^= piv[v.bit_length()]
        if v:
            piv[v.bit_length()] = v
            B.append(j)
    assert len(B) == 13
    J = sorted(set(range(17))-set(B))
    AB = A[:,B]
    det = abs(int(AB.det()))
    assert det % 2
    # Integer Gale dual; its scale is a unit over both fields.
    D = sp.zeros(17,4)
    T = -det * AB.inv() * A[:,J]
    for i,j in enumerate(B):
        D[j,:] = T[i,:]
    for i,j in enumerate(J):
        D[j,i] = det
    assert A*D == sp.zeros(13,4) and all(v.is_Integer for v in D)
    assert 24*max(abs(int(v)) for v in D)**4 < 2**63
    V = np.array(D.tolist(), dtype=np.int64)[omit]
    return sum(s * V[:,range(4),p].prod(axis=1) for p,s in perms)

def ranks(isbasis):
    ind = np.zeros(N, dtype=bool)
    ind[bmasks[isbasis]] = True
    for i in range(17):
        a,b = ind.reshape(-1,2,1<<i).transpose(1,0,2)
        a |= b
    r = np.where(ind, size, np.int8(0))
    for i in range(17):
        a,b = r.reshape(-1,2,1<<i).transpose(1,0,2)
        np.maximum(a,b,out=b)
    return r

def restrictions(r):
    k = 1<<15
    return (r[:k], r[:2*k], np.concatenate((r[:k],r[2*k:3*k])), r)

def compute(r):
    n = len(r).bit_length()-1
    R = int(r[-1])
    assert R == 13
    flat = np.ones(len(r),dtype=bool)
    core = np.zeros(len(r),dtype=np.int32)
    for i in range(n):
        k = 1<<i
        a,b = r.reshape(-1,2,k).transpose(1,0,2)
        equal = a == b
        flat.reshape(-1,2,k)[:,0,:] &= ~equal
        core.reshape(-1,2,k)[:,1,:] |= k*equal.astype(np.int32)
    fs = np.flatnonzero(flat)
    # The core is the union of circuits in a flat. Outside the core
    # the restriction consists entirely of coloops.
    keys = 32*core[fs] + size[fs]
    _, first, ids, mult = np.unique(keys,return_index=True,return_inverse=True,
                                     return_counts=True)
    rep = fs[first]
    rr = [int(a) for a in r[rep]]
    label = np.full(len(r),-1,dtype=np.int32)
    label[fs] = ids
    cube = label.reshape((2,)*n)
    F,flags = {},{}
    for t in sorted(range(len(rep)), key=rr.__getitem__):
        d = rr[t]
        if not d:
            F[t],flags[t] = [1],np.ones(1,dtype=np.int64)
            continue
        sel = tuple(slice(None) if int(rep[t]) & (1<<i) else 0
                    for i in reversed(range(n)))
        cnt = np.bincount(cube[sel].ravel()+1,minlength=len(rep)+1)[1:]
        assert cnt[t] == 1
        cnt[t] = 0
        byrank = [[0]*(s+1) for s in range(d)]
        # flags[t][mask] counts chains in the open lower interval.
        # Every such count is bounded by the number of ordered bases,
        # at most 17!/4! for ranks <= 13 in these matroids.
        f = np.zeros(1<<(d-1),dtype=np.int64)
        f[0] = 1
        for u in np.flatnonzero(cnt):
            s,w = rr[u],int(cnt[u])
            assert s < d
            for j,a in enumerate(F[u]):
                byrank[s][j] += w*a
            if s:
                bit = 1<<(s-1)
                f[bit:2*bit] += w*flags[u]
        out = [0]*(d+1)
        for s,row in enumerate(byrank):
            gap = d-s
            sign = -((-1)**gap)
            for j,a in enumerate(row):
                for k in range(gap+1):
                    out[j+k] += sign*a
        assert out == out[::-1]
        F[t],flags[t] = out,f

    H = [0]*(R+1)
    for t,p in F.items():
        gap = R-rr[t]
        w = int(mult[t])*(-1)**gap
        for j,a in enumerate(p):
            H[j+gap] += w*a
    assert H.pop() == 0 and H == H[::-1]
    mob = sum((-1)**k*int(np.count_nonzero((r==R) & (size[:len(r)]==k)))
              for k in range(R,n+1))
    assert H[0] == (-1)**R*mob

    resid = H.copy()
    g = []
    for j in range((R-1)//2+1):
        a = resid[j]
        g.append(a)
        for k in range(R-2*j):
            resid[j+k] -= a*comb(R-1-2*j,k)
    assert not any(resid)
    h = flags[int(label[-1])].copy()
    for i in range(R-1):
        a,b = h.reshape(-1,2,1<<i).transpose(1,0,2)
        b -= a
    assert h.min() >= 0
    check = [0]*len(g)
    for S in range(1<<(R-2)):
        if not S & (S<<1):
            check[S.bit_count()] += int(h[len(h)-1-S])
    assert g == check
    return tuple(g),tuple(H),len(fs)

def variations(signs):
    s = [a for a in signs if a]
    return sum(a != b for a,b in zip(s,s[1:]))

def sturm(g):
    P = sp.Poly.from_list(list(reversed(g)),z,domain=sp.QQ)
    S = P.exquo(P.gcd(P.diff()))
    seq = S.sturm()
    v = tuple(variations([int(sp.sign(p.eval(0) if end==0 else
                                     p.LC()*end**p.degree())) for p in seq])
              for end in (-1,0,1))
    return P.degree(),S.degree(),v

rows, cert, diff = {}, {}, {}
for extra in missing:
    dets = determinants(extra)
    rq,rb = ranks(dets!=0), ranks(dets%2!=0)
    assert (rq[1023],rb[1023]) == (10,9)
    for chords,(q,b) in enumerate(zip(restrictions(rq),restrictions(rb))):
        assert np.all(q >= b)
        diff[extra,chords] = (int(np.count_nonzero(q!=b)),int((q-b).max()))
        for name,r in [("Q",q),("F2",b)]:
            g,H,nf = compute(r)
            rows[extra,chords,name] = (g,H,nf)
            if g not in cert:
                cert[g] = sturm(g)
            d,e,(vm,v0,vp) = cert[g]
            if vm-vp < e or v0-vp > 0:
                print("HIT",extra,chords,name,g,H,cert[g],flush=True)

print("cases",len(rows),"distinct G",len(cert),"certificates",
      Counter(cert[g] for g,H,nf in rows.values()))
for ch in range(4):
    keys = [(a,ch) for a in missing]
    print("chords",ch,"differing rank masks range",
          (min(diff[k][0] for k in keys),max(diff[k][0] for k in keys)),
          "max rank gap",max(diff[k][1] for k in keys),
          "flat count ranges Q,F2",
          [(min(rows[k+(f,)][2] for k in keys),max(rows[k+(f,)][2] for k in keys))
           for f in ("Q","F2")],
          "coefficientwise strict Q>F2 pairs",
          sum(all(a>b for a,b in zip(rows[k+("Q",)][0],rows[k+("F2",)][0])) for k in keys))
for ch in (0,3):
    for f in ("F2","Q"):
        print("example",missing[0],ch,f,rows[missing[0],ch,f])

if all(c==(6,6,(6,0,0)) for c in cert):
    intervals = [sp.Poly.from_list(list(reversed(g)),z).intervals(eps=sp.Rational(1,2**36))
                 for g in cert]
    cuts = []
    for i in range(5):
        lo = max(a[i][0][1] for a in intervals)
        hi = min(a[i+1][0][0] for a in intervals)
        print("common gap inner bounds",i,lo,hi)
        if lo < hi:
            cand = [-sp.Integer(2)**k for k in range(-48,16) if lo < -sp.Integer(2)**k < hi]
            cuts.append(max(cand,key=lambda q:min(lo/q,q/hi)) if cand else (lo+hi)/2)
    if len(cuts)==5:
        margins = []
        for i,q in enumerate(cuts):
            a,b = map(int,q.as_numer_denom())
            margins.append(min((-1)**(i+1)*sum(c*a**j*b**(6-j) for j,c in enumerate(g))
                               for g in cert))
        assert min(margins)>0
        print("shared cuts left to right",cuts,"signed numerator minima",margins)
```
