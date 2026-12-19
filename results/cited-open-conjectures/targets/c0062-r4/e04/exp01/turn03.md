```python
from itertools import permutations, product, accumulate
from math import prod
from time import monotonic
import numpy as np

def separated_box(r):
    # The first three gaps leave at most r boxes below row 3. Include all
    # their possible partitions, not just the single fourth row.
    caps = (r, r, r) + tuple(range(r-1, 0, -1))
    m = len(caps) + 1
    lam = (3*r, 2*r, r) + (0,)*(m-3)
    delta = tuple(reversed(range(m)))
    S = 10*r + sum(caps) + 1
    Amax = sum(x*(x-1)//2 for x in lam)
    # J is polynomial, and inversion of (q,t) fixes monic P. Thus its
    # bidegrees are bounded by the arm sum and the leg-plus-one sum.
    grid = list(product(*(range(v+1) for v in caps)))
    def weight(g):
        return tuple(v+a-b for v,a,b in zip(lam,(0,)+g,g+(0,)))
    weights = list(map(weight,grid))
    targets = sorted({w for w in weights if min(w)>=0 and w==tuple(sorted(w,reverse=True))},
                     reverse=True)
    perms = [(p, (-1)**sum(p[i]<p[j] for i in range(m) for j in range(i+1,m)))
             for p in permutations(delta)]
    def mul(a,h):
        b = np.zeros(len(a)+h, dtype=object)
        b[:len(a)] = a
        b[h:] -= a
        return b
    def div(a,h):
        if not a.any():
            return np.array([0],dtype=object)
        assert len(a)>h
        b = np.zeros(((len(a)+h-1)//h)*h,dtype=object)
        b[:len(a)] = a
        rows = b.reshape(-1,h)
        np.cumsum(rows,axis=0,out=rows)
        assert not rows[-1].any()
        return b[:len(a)-h]
    def factor(L,ee):
        return (sum(min(L,e) for e in ee), tuple(abs(L-e) for e in ee),
                (-1)**sum(e<L for e in ee))
    seed = np.array([1],dtype=object)
    for i,w in enumerate(lam):
        for j in range(1,w+1):
            seed = mul(seed, S*(w-j)+1+sum(x>=j for x in lam[i+1:]))
    J = {lam:seed}
    spectrum = tuple(S*w+p for w,p in zip(lam,delta))
    for mu in targets[1:]:
        diag = tuple(S*w+p for w,p in zip(mu,delta))
        L = min(set(spectrum)-set(diag))
        s0,hs0,sign0 = factor(L,diag)
        pieces = []
        for p,parity in perms[1:]:
            w = tuple(x+y-z for x,y,z in zip(mu,delta,p))
            if min(w)<0:
                continue
            nu = tuple(sorted(w,reverse=True))
            if nu not in J:
                assert any(x>y for x,y in zip(accumulate(nu),accumulate(lam)))
                continue
            ee = tuple(S*x+y for x,y in zip(w,p))
            if L in ee:
                continue
            s,hs,sign = factor(L,ee)
            b = J[nu]
            for h in hs:
                b = mul(b,h)
            pieces.append((s,b,-parity*sign*sign0))
        assert pieces
        a = np.zeros(max(s+len(b) for s,b,_ in pieces),dtype=object)
        for s,b,sign in pieces:
            if sign==1:
                a[s:s+len(b)] += b
            else:
                a[s:s+len(b)] -= b
        assert not a[:s0].any()
        a = a[s0:]
        for h in sorted(hs0,reverse=True):
            a = div(a,h)
        nz = np.flatnonzero(a)
        J[mu] = a[:1+int(nz[-1])] if len(nz) else a[:1]
        assert len(J[mu]) <= S*Amax+10*r+1

    D = S*Amax+S-1
    F = np.zeros((len(grid),D+1),dtype=object)
    for i,w in enumerate(weights):
        a = J.get(tuple(sorted(w,reverse=True)))
        if min(w)>=0 and a is not None:
            F[i,:len(a)] = a
    stride = [prod(v+1 for v in caps[j+1:]) for j in range(m-1)]
    for u in range(m-1):
        for v in range(u+1,m):
            old,F = F,F.copy()
            step = sum(stride[u:v])
            for i,g in enumerate(grid):
                if min(g[u:v])>0:
                    F[i] -= old[i-step]
                    F[i,1:] += F[i-step,:-1]
    return {mu:[(*divmod(int(i),S),int(row[i])) for i in np.flatnonzero(row)]
            for mu,row in zip(weights,F) if mu in J}

def differences(a):
    while a:
        yield a[0]
        a = [v-u for u,v in zip(a,a[1:])]

def certify(r):
    start = monotonic()
    family = separated_box(r)
    n = 6*r
    totals = [0]*5
    failed = []
    lengths = {}
    for mu,terms in family.items():
        ell = sum(x>0 for x in mu)
        lengths[ell] = lengths.get(ell,0)+1
        N = max(a for a,b,c in terms)
        B = max(b for a,b,c in terms)
        K = B+1
        def specialize(k):
            h = [0]*(N*k+B+1)
            for a,b,c in terms:
                h[a*k+b] += c
            for _ in range(n):
                h = list(accumulate(h))
                assert h.pop()==0
            return h
        for k in range(1,K):
            h = specialize(k)
            totals[0] += len(h)
            totals[1] += sum(c>0 for c in h)
            if min(h)<0:
                d = next(i for i,c in enumerate(h) if c<0)
                print("CANDIDATE",r,mu,k,d,h[d],flush=True)
                return False
        # These n divisions also certify polynomiality at every k: each
        # order-j moment of F(t^k,t) is a polynomial in k of degree <=j<n.
        hs = [specialize(K+s) for s in range(n)]
        def val(s,d):
            return hs[s][d] if d<len(hs[s]) else 0
        for A in range(N+1):
            for b in range(B):
                cc = list(differences([val(s,A*(K+s)+b) for s in range(n)]))
                totals[2] += 1
                if min(cc)<0:
                    failed.append((mu,A,b,"line",min(cc)))
            # k=K+x+y, d=A*k+B+x. The active numerator terms are fixed.
            tri = [[val(x+y,A*(K+x+y)+B+x) for y in range(n-x)] for x in range(n)]
            least = 0
            while tri:
                least = min(least,*differences(tri[0]))
                tri = [[v-u for u,v in zip(row1,row2)]
                       for row1,row2 in zip(tri,tri[1:])]
            totals[3] += 1
            if least<0:
                failed.append((mu,A,None,"gap",least))
        totals[4] += len(terms)
        if mu[:4]==(2*r,2*r,r,r):
            witness = list(differences([val(s,(r+1)*(K+s)) for s in range(n)]))
            h = specialize(2)
            nz = [d for d,c in enumerate(h) if c]
            print("corner",r,"K",K,"[t^((r+1)k)] Newton coefficients in k-K",
                  witness,"k=2 support endpoints and endpoint coefficients",
                  (nz[0],nz[-1],h[nz[0]],h[nz[-1]]),flush=True)
    print("r",r,"targets by length",lengths,
          "small-k degrees, positive, all-k lines, gaps, bivariate terms",totals,
          "inconclusive Newton regions",len(failed),"first",failed[:3],
          "seconds",round(monotonic()-start,1),flush=True)
    return True

for r in (2,3):
    if not certify(r):
        break
```
