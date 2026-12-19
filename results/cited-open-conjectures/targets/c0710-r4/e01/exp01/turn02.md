```python
from itertools import combinations, product, islice
from math import gcd, prod, isqrt
from collections import defaultdict
import numpy as np
from sympy import factorint

def B(m):
    b = 3*m - 1 - m%2
    return 1 + (b*b - 1)//24

# There are c=2^omega(D) allowed residues modulo 2D. Thus for
# u=floor((m-1)/c)>=1 the root span is at least 2Du and m<=2cu.
# Consequently L-B > (D-9c^2)*u^2/6. In particular every D with
# omega(D)<=2 outside the following small exceptions is settled for m>=5.
for k in (1, 2):
    exc = [D for D in range(2, 9*4**k) if gcd(D, 6)==1 and len(factorint(D))==k]
    print("omega", k, "exceptions already searched in turn 1:", exc, flush=True)

P = (5, 7, 11, 13, 17, 19, 23, 29)
sf = {prod(v) for k in (5, 6, 7) for v in combinations(P, k)
      if prod(v) <= 60_000_000}
mixed = {prod(P[:k])*p for k in (5, 6) for p in P[:k]}
Ds = sorted(sf | mixed)
CAP = 512

def search(D):
    fac = sorted((int(p), int(e)) for p,e in factorint(D).items())
    c = 2**len(fac)
    q,h,H = 24*D,6*D,2*c
    assert D-9*c*c > 6*CAP and (2*h)**2 < 2**63
    mods = [6] + [p**e for p,e in fac]
    reps = [(1,)] + [tuple(x for x in range(1, v//2+1) if x%p)
                       for (p,e),v in zip(fac,mods[1:])]
    crt = [h//v * pow(h//v,-1,v) for v in mods]
    assert sum(a*max(b) for a,b in zip(crt,reps)) < 2**63
    signs = np.array(list(product((-1,1), repeat=len(mods))), dtype=np.int64).T
    it = product(*reps)
    best = None
    seen = 0
    while batch := list(islice(it, 512)):
        seen += len(batch)
        R = ((np.asarray(batch,dtype=np.int64)*crt) @ signs) % h
        R.sort(axis=1)
        E = np.concatenate((R, R[:,:c]+h),axis=1)
        E *= E
        S = E[:,:H]
        lo = 5
        while lo <= c:
            hi = min(c,lo+lo//2)
            cap = CAP if best is None else best[0]
            # For this whole bin use the shortest candidate span and
            # the longest benchmark span; discard only provably worse starts.
            rr,ii = np.nonzero(E[:,lo-1:lo-1+H]-S <= q*(B(hi)-1+cap))
            if len(ii):
                first = S[rr,ii]
                for m in range(lo,hi+1):
                    last = E[rr,ii+m-1]
                    gaps = (last-first)//q - (B(m)-1)
                    n = int(gaps.argmin())
                    g = int(gaps[n])
                    if g <= CAP:
                        w = (g,m,isqrt(int(first[n])),isqrt(int(last[n])))
                        if best is None or w < best:
                            best = w
            lo = hi+1
    assert seen == prod(map(len,reps))
    if best is not None:
        g,m,r,z = best
        L = 1+(z*z-r*r)//q
        assert (z*z-r*r)%q==0 and L-B(m)==g and gcd(r,q)==1
        hits = [n for n in range(L) if isqrt(r*r+q*n)**2 == r*r+q*n]
        assert len(hits)==m and hits[0]==0 and hits[-1]==L-1
    return seen, H, best

groups = defaultdict(list)
print("new scan moduli:",len(Ds),flush=True)
for D in Ds:
    classes,H,w = search(D)
    k = (H//2).bit_length()-1
    groups[(k,D in sf)].append((D,classes,w))
    if k==7 or D in (85085,1616615):
        print("D, classes, (min gap,m,r,z):",D,classes,w,flush=True)
    if w is not None and w[0]<0:
        g,m,r,z=w
        N=B(m)-1
        def hits(a,q):
            return [(n,isqrt(a+q*n)) for n in range(N) if isqrt(a+q*n)**2==a+q*n]
        cand,base=hits(r*r,24*D),hits(1,24)
        assert len(cand)>=m and len(base)==m-1
        print("COUNTEREXAMPLE:",dict(N=N,a=r*r,q=24*D,candidate=cand,benchmark=base))
        break
else:
    for key,rows in sorted(groups.items()):
        found=[(w,D) for D,_,w in rows if w is not None]
        print("(omega,squarefree), moduli, classes, best (w,D), moduli with min>512:",
              key,len(rows),sum(x[1] for x in rows),min(found,default=None),len(rows)-len(found))
    print("TOTAL classes:",sum(x[1] for rows in groups.values() for x in rows))
```
