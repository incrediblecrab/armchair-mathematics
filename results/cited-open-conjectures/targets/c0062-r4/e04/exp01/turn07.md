```python
from collections import Counter
from itertools import accumulate, permutations, product
from math import comb, prod
from time import monotonic
import numpy as np

def numerators(r):
    lam = (3*r, 2*r, r)
    caps = (r, r, r) + tuple(range(r-1, 0, -1))
    m = 1 + len(caps)
    S = 10*r + sum(caps) + 1
    Amax = sum(comb(w, 2) for w in lam)
    D = Amax*S + 10*r
    G = list(product(*(range(c+1) for c in caps)))
    weights = [tuple(x+a-b for x,a,b in zip(lam+(0,)*(m-3), (0,)+g, g+(0,)))
               for g in G]
    targets = sorted({tuple(x for x in w if x) for w in weights
                      if min(w)>=0 and w==tuple(sorted(w, reverse=True))}, reverse=True)
    seed = np.array([1], dtype=np.int64)
    for i,w in enumerate(lam):
        for j in range(1,w+1):
            h = S*(w-j) + 1 + sum(v>=j for v in lam[i+1:])
            a = np.zeros(len(seed)+h, dtype=np.int64)
            a[:len(seed)] = seed
            a[h:] -= seed
            seed = a
    assert len(seed)==D+1 and 6*r<63
    def height(a):
        return max(-int(a.min()), int(a.max()))
    J = {lam:seed}
    ht = {lam:height(seed)}
    pp = {}
    for mu in targets[1:]:
        ell = len(mu)
        delta = tuple(reversed(range(ell)))
        if ell not in pp:
            pp[ell] = [(p, (-1)**sum(p[i]<p[j] for i in range(ell) for j in range(i+1,ell)))
                       for p in permutations(delta) if p!=delta]
        lm = lam+(0,)*(ell-3)
        E = [S*x+y for x,y in zip(lm,delta)]
        den = Counter(S*x+y for x,y in zip(mu,delta))
        den.subtract(E)
        dd = sorted((d,c) for d,c in den.items() if c)
        s,lead = dd[0]
        assert abs(lead)==1
        rhs = Counter()
        for p,sign in pp[ell]:
            w = tuple(x+y-z for x,y,z in zip(mu,delta,p))
            if min(w)<0: continue
            nu = tuple(sorted((x for x in w if x),reverse=True))
            if nu not in J:
                assert nu[0]>lam[0] or sum(nu[:2])>sum(lam[:2])
                continue
            for d in E: rhs[nu,d] += sign
            for x,y in zip(w,p): rhs[nu,S*x+y] -= sign
        bound = sum(abs(c)*ht[v] for (v,d),c in rhs.items())
        a = np.zeros(D+1+max(dd[-1][0],max(d for v,d in rhs)),
                     dtype=np.int64 if bound<1<<63 else object)
        for (v,d),c in rhs.items():
            if c:
                b = J[v]
                if a.dtype==object: b = b.astype(object,copy=False)
                a[d:d+len(b)] += c*b
        a = a.tolist()
        assert not any(a[:s])
        q = []
        for i in range(D+1):
            x = lead*a[i+s]
            q.append(x)
            if x:
                for d,c in dd[1:]: a[i+d] -= c*x
        assert not any(a[s+D+1:])
        ht[mu] = max(-min(q),max(q))
        J[mu] = np.array(q,dtype=np.int64 if ht[mu]<1<<63 else object)

    # Target degrees in the small prefix grid are bounded even with a split tail.
    # Work in every variable directly, independent of the previous tail conversion.
    assert max(ht.values())<1<<63
    F = np.zeros((len(G),Amax*S+S), dtype=np.int64)
    for i,w in enumerate(weights):
        if min(w)>=0:
            b = J.get(tuple(sorted((x for x in w if x),reverse=True)))
            if b is not None: F[i,:len(b)] = b
    strides = [prod(v+1 for v in caps[j+1:]) for j in range(m-1)]
    for u in range(m-1):
        for v in range(u+1,m):
            step = sum(strides[u:v])
            ids = [i for i,g in enumerate(G) if min(g[u:v])>0]
            assert height(F)*2*(1+min(caps[u:v])) < 1<<63
            for i in reversed(ids): F[i] -= F[i-step]
            for i in ids: F[i,1:] += F[i-step,:-1]
    result = {}
    for i,w in enumerate(weights):
        if min(w)>=0 and w==tuple(sorted(w,reverse=True)):
            mu = tuple(x for x in w if x)
            result[mu] = [(*divmod(int(j),S),int(F[i,j])) for j in np.flatnonzero(F[i])]
    assert set(result)==set(targets)
    return result

def certify(r):
    t0 = monotonic()
    family = numerators(r)
    print("bivariate extraction r,targets,seconds",r,len(family),round(monotonic()-t0,2),
          flush=True)
    n = 6*r
    Amax = 7*r*r-3*r
    requested = {2,3,4,r,r+1,2*r+1}
    totals = Counter()
    corner = None
    for mu,terms in family.items():
        a0,b0,_ = min(terms)
        N,bN,_ = max(terms)
        B = max(b for a,b,c in terms)
        K = B+1
        assert bN>=n, (mu,bN)
        def specialize(k):
            h = [0]*(N*k+B+1)
            for a,b,c in terms: h[a*k+b] += c
            for _ in range(n):
                h = list(accumulate(h))
                assert h.pop()==0
            return h
        for k in range(1,K):
            h = specialize(k)
            if min(h)<0:
                d = next(i for i,c in enumerate(h) if c<0)
                print("CANDIDATE",r,mu,k,d,h[d],flush=True)
                return False
            lo = next(i for i,c in enumerate(h) if c)
            hi = len(h)-1-next(i for i,c in enumerate(reversed(h)) if c)
            nn = sum(c>0 for c in h)
            totals["finite entries"] += len(h)
            totals["finite interior zeros"] += hi-lo+1-nn
            if k in requested:
                totals["requested polynomials"] += 1
                totals["requested entries"] += Amax*k+7*r+comb(r,2)+1
                totals["requested positive"] += nn
            if mu==(2*r,2*r,r,r):
                assert (lo,hi,h[lo],h[hi])==(r*k,Amax*k+7*r,1,1)
        assert max(requested)<K
        hs = [specialize(K+s)+[0]*(n+K+n) for s in range(n)]
        for A in range(N+1):
            block = np.array([h[A*(K+s):A*(K+s)+B] for s,h in enumerate(hs)],
                             dtype=object)
            lo,hi = a0*K+b0,N*K+bN-n
            # At k=K these are the constant Newton coefficients. The order
            # of either endpoint against every line/gap stays fixed for k>=K.
            for j,c in enumerate(block[0]):
                totals["line support mismatches"] += (c>0)!=(lo<=A*K+j<=hi)
            totals["lines"] += B
            neg = np.zeros(B,dtype=bool)
            while len(block):
                neg |= block[0]<0
                block = block[1:]-block[:-1]
            totals["inconclusive lines"] += int(neg.sum())
            tri = [[hs[x+y][A*(K+x+y)+B+x] for y in range(n-x)] for x in range(n)]
            totals["gap support mismatches"] += (tri[0][0]>0)!=(a0<=A<N)
            least = 0
            while tri:
                row = tri[0]
                while row:
                    least = min(least,row[0])
                    row = [v-u for u,v in zip(row,row[1:])]
                tri = [[v-u for u,v in zip(row1,row2)]
                       for row1,row2 in zip(tri,tri[1:])]
            totals["gaps"] += 1
            totals["inconclusive gaps"] += least<0
        totals["nonzero bivariate terms"] += len(terms)
        if mu==(2*r,2*r,r,r):
            assert (a0,b0,N,bN-n)==(r,0,Amax,7*r)
            assert min(terms)[2]==max(terms)[2]==1
            corner = (K,(a0,b0),(N,bN-n),int(hs[0][(r+1)*K]))
    print("r",r,dict(totals),"corner (K, min/max affine endpoints, [t^((r+1)K)]H_K)",
          corner,"seconds",round(monotonic()-t0,2),flush=True)
    return True

for r in (2,3,4):
    if not certify(r): break
```
