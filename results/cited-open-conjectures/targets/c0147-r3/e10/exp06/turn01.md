```python
from functools import cache
from itertools import accumulate
from collections import Counter
from math import comb, factorial, prod
import numpy as np

def parts(n, cap):
    if not n:
        yield ()
    for h in range(min(n, cap), 0, -1):
        for p in parts(n-h, h):
            yield (h,) + p

@cache
def removals(lam, h):
    L = len(lam)
    B = tuple(v+L-1-i for i, v in enumerate(lam))
    out = []
    for i, v in enumerate(B):
        w = v-h
        if w < 0 or w in B:
            continue
        sign = (-1)**sum(w < b < v for b in B)
        S = sorted(B[:i]+B[i+1:]+(w,), reverse=True)
        nu = tuple(b-L+1+j for j,b in enumerate(S) if b-L+1+j)
        out.append((nu, sign))
    return out

@cache
def chi(lam, rho):
    if not rho:
        return int(not lam)
    return sum(s*chi(nu, rho[1:]) for nu,s in removals(lam,rho[0]))

def layers(mu, Q):
    n = sum(mu)
    fac = factorial(n)
    ps = list(parts(n,n))
    bound = list(accumulate(mu)) + [n]*n
    ls = [l for l in ps if all(x <= y for x,y in zip(accumulate(l),bound))]
    assert ls[0] == mu
    X = np.array([[chi(l,p) for p in ps] for l in ls], dtype=object)
    chi.cache_clear()
    removals.cache_clear()
    nz = np.array([fac//prod(r**m*factorial(m) for r,m in Counter(p).items())
                   for p in ps], dtype=object)
    g = X @ (X[0]*nz)
    assert g[0] == fac and not np.any(g[1:])

    # The power-sum Gram multiplier is N(q)*D(t).
    N = np.zeros((n+1,len(ps)), dtype=object)
    D = np.zeros((4,len(ps)), dtype=object)
    for col,p in enumerate(ps):
        u, v = [1]+[0]*n, [1,0,0,0]
        for r in p:
            for a in range(n,r-1,-1):
                u[a] -= u[a-r]
            for i in range(r,4):
                v[i] += v[i-r]
        N[:,col], D[:,col] = u,v

    top = np.zeros((4,Q+1), dtype=object)
    top[0,0] = 1
    for row,h in enumerate(mu):
        for col in range(1,h+1):
            arm = h-col
            power = 1+sum(x>=col for x in mu[row+1:])
            for i in range(3,power-1,-1):
                top[i,arm:] -= top[i-power,:Q+1-arm]

    F = np.zeros((4,Q+1,len(ls)), dtype=object)
    H = np.zeros((4,Q+1,len(ps)), dtype=object)
    NH = np.zeros_like(H)
    for i in range(4):
        for a in range(Q+1):
            m = min(n,a)
            Kq = (N[1:m+1]*H[i,a-m:a][::-1]).sum(axis=0)
            K = Kq.copy()
            for h in range(1,i+1):
                K += D[h]*NH[i-h,a]
            # Hall-Schur Gram matrix at (0,0) is the identity.
            # Enforce (2.1) against every strictly dominated Schur.
            num = -(X[1:] @ (K*nz))
            assert not np.any(num % fac)
            F[i,a,0] = top[i,a]
            F[i,a,1:] = num//fac
            H[i,a] = F[i,a] @ X
            NH[i,a] = H[i,a]+Kq
    A = sum(comb(h,2) for h in mu)
    assert not np.any(F[:,A+1:])
    return ls,F

def finite_band(mu):
    n = sum(mu)
    ls,F = layers(mu,63)
    # n prefix sums multiply each numerator layer by (1-q)^(-n).
    G = F
    for _ in range(n):
        G = G.cumsum(axis=1)
    pos = zero = neg = partialneg = lostpos = 0
    mx, witness, cancellation = 0,None,None
    for k in range(2,17):
        for d in range(3*k,4*k):
            rows = [G[i,d-i*k] for i in range(4)]
            partial = rows[0]+rows[1]+rows[2]
            full = partial+rows[3]
            pos += int((full>0).sum())
            zero += int((full==0).sum())
            neg += int((full<0).sum())
            partialneg += int(((partial<0)&(full>=0)).sum())
            lostpos += int(((partial>0)&(full==0)).sum())
            mx = max(mx,max(full))
            if witness is None and np.any(full<0):
                l = next(j for j,x in enumerate(full) if x<0)
                witness = (ls[l],k,d,[v[l] for v in rows])
            if cancellation is None:
                for l,x in enumerate(full):
                    if x==0 and rows[3][l]!=0:
                        cancellation = (ls[l],k,d,[v[l] for v in rows])
                        break
    print("BAND",mu,"shapes",len(ls),"pos/zero/neg",(pos,zero,neg),
          "max",mx,"partial-negative repaired",partialneg,
          "partial-positive to zero",lostpos,"zero example",cancellation,
          "negative witness",witness,flush=True)

for m in [(5,5,2,2),(6,5,2,2),(6,5,3,2)]:
    finite_band(m)

def differences(v):
    v = list(v)
    while v:
        yield v[0]
        v = [b-a for a,b in zip(v,v[1:])]

def infinite_band(mu,targets,js,kmin):
    n = sum(mu)
    A = sum(comb(h,2) for h in mu)
    ls,F = layers(mu,A)
    m = n-1
    for lam in targets:
        b = F[:,:,ls.index(lam)].tolist()
        @cache
        def term(i,x):
            return sum(c*comb(x-a+m,m) for a,c in enumerate(b[i][:x+1]) if c)
        def val(j,k,r):
            return sum(term(i,(j-i)*k+r) for i in range(j+1))
        finite, uni, bi = Counter(),Counter(),Counter()
        bad, bad_diff = [],[]
        sg = lambda x: (x>0)-(x<0)
        for k in range(kmin,A+1):
            for j in js:
                for r in range(k):
                    x = val(j,k,r)
                    finite[sg(x)] += 1
                    if x<0 and not bad:
                        bad.append((k,j*k+r,x))
        for j in js:
            for r in range(A+1):
                f = [val(j,A+1+u,r) for u in range(m+1)]
                for order,x in enumerate(differences(f)):
                    uni[sg(x)] += 1
                    if x<0 and len(bad_diff)<3:
                        bad_diff.append(("fixed r",j,r,order,x))
            # r=A+1+v, k=r+1+u. Take every mixed difference of total order <=m.
            du = [list(differences(val(j,A+2+v+u,A+1+v)
                                   for u in range(m-v+1))) for v in range(m+1)]
            for h in range(m+1):
                for vorder,x in enumerate(differences(du[v][h] for v in range(m-h+1))):
                    bi[sg(x)] += 1
                    if x<0 and len(bad_diff)<3:
                        bad_diff.append(("mixed",j,h,vorder,x))
        if bad_diff:
            for k in range(A+1,4*A+1):
                for j in js:
                    for r in range(k):
                        x = val(j,k,r)
                        if x<0 and not bad:
                            bad.append((k,j*k+r,x))
        tally = lambda c: tuple(c[h] for h in (1,0,-1))
        k = 3
        d = 4*k-1
        check = [term(i,d-i*k) for i in range(4)]
        print("ALL-K",mu,lam,"A",A,"j",list(js),"finite +/-/0 as (pos,zero,neg)",
              tally(finite),"fixed-r differences",tally(uni),"mixed differences",tally(bi),
              "k=3 d=11 layers",check,"sum",sum(check),
              "negative values",bad,"negative differences",bad_diff,flush=True)
        if bad or bad_diff:
            print("numerator layers",b,flush=True)
        term.cache_clear()

infinite_band((7,5,3,2,2),[(4,4,4,4,2,1),(5,4,4,3,2,1),(4,4,4,3,2,2)],range(4),3)
infinite_band((7,5,3,3,1),[(4,4,4,4,2,1)],(3,),3)
infinite_band((6,6,3,3),[(5,4,4,4,1)],(3,),3)
```
