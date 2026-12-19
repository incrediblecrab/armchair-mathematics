```python
from collections import Counter
from functools import cache
from itertools import accumulate
from math import comb
from time import monotonic

@cache
def strip(old, new):
    f = Counter()
    for j in range(3):
        if old[j] == new[j]:
            continue
        for i in range(1, old[j]+1):
            if any(u < i <= v for u,v in zip(old,new)):
                continue
            arm = sum(h >= i for h in old[j+1:])
            for h,sgn in ((new[j],1),(old[j],-1)):
                f[arm,h-i+1] += sgn
                f[arm+1,h-i] -= sgn
    return tuple((a,b,m) for (a,b),m in f.items() if m)

def pieri(r):
    n = 6*r
    lam = (3*r,2*r,r)  # column heights
    A = 4*r
    # Inversion of (q,t) preserves monic P. Hence deg_t J <= n+n(lambda).
    # Its Schur support is alpha <= lambda, and deg K_{alpha,mu}=n(mu)-n(alpha).
    K = 1+n*(n+1)//2
    # Bound signed digits independently of the Pieri cancellations.
    # In two variables, omega J[X/(1-t)] is q^A Htilde_lambda[X;1/q,t].
    # Its weight-i monomial coefficient has l1 norm binom(n,i) by binary HHL.
    # W_(n-j,j) has weight-i coefficient [n-2j choose i-j]_t.
    bounds = []
    for i in range(3*r):
        bounds.append(comb(n,i)+sum(v*comb(n-2*j,i-j)
                                    for j,v in enumerate(bounds)))
    bound = max(v << (n-i) for i,v in enumerate(bounds))
    width = (bound.bit_length()+1+7)//8
    bits = 8*width
    base = 1 << bits
    nd = (A+1)*K
    L = bits*nd
    mask = (1 << L)-1

    def apply(v,f,hl=False):
        for a,b,m in f:
            if hl and a:
                continue
            z = bits*(a*K+b)
            assert z
            if z >= L:
                continue
            if m > 0:
                for _ in range(m):
                    v = (v-(v << z)) & mask
            else:
                for _ in range(-m):
                    d = z
                    while d < L:
                        v = (v+(v << d)) & mask
                        d *= 2
        return v

    hook = Counter((sum(x >= i for x in lam[j+1:]),h-i+1)
                   for j,h in enumerate(lam) for i in range(1,h+1))
    w = {lam:apply(1,[(a,b,m) for (a,b),m in hook.items()])}
    out = [0]*(3*r)
    for a in range(lam[0],n+1):
        for b in range((n-a+1)//2,min(a,n-a)+1):
            c = n-a-b
            row = (a,b,c)
            v = w.pop(row,0)
            if not v:
                continue
            diag = 0
            for j in range(b+1):
                mid = (a+b-j,j,0)
                f = strip((a,0,0),mid)
                u,u0 = apply(v,f),apply(v,f,True)
                for z in range(min(c,j)+1):
                    for y in range(j,min(mid[0],n-z-mid[0])+1):
                        col = (n-y-z,y,z)
                        f2 = strip(mid,col)
                        if col != row:
                            assert col > row
                            w[col] = (w.get(col,0)-apply(u,f2)) & mask
                        else:
                            assert not f and not f2
                            diag += 1
                        if not z and y < len(out):
                            out[y] = (out[y]+apply(u0,f2,True)) & mask
            assert diag == 1
    assert not w
    fs = []
    for v in out:
        raw = v.to_bytes(nd*width,"little")
        f = {}
        carry = 0
        for p in range(nd):
            z = int.from_bytes(raw[p*width:(p+1)*width],"little")+carry
            carry = int(z >= base//2)
            z -= carry*base
            if z:
                f[divmod(p,K)] = z
        fs.append(f)
    ctrl = [1]
    for i in range(1,n+1):
        ctrl = [x-y for x,y in zip(ctrl+[0]*i,[0]*i+ctrl)]
    assert fs[0] == {(A,b):z for b,z in enumerate(ctrl) if z}
    return fs

def remove_factorials(f,s,n):
    # F=(t;t)_s (t;t)_(n-2s) C. Check each division in Z[q,t].
    ans = {}
    for a in sorted({a for a,b in f}):
        p = [f.get((a,b),0) for b in range(1+max(b for aa,b in f if aa==a))]
        for m in (*range(1,s+1),*range(1,n-2*s+1)):
            for i in range(m,len(p)):
                p[i] += p[i-m]
            assert len(p)>m and not any(p[-m:])
            del p[-m:]
        ans.update({(a,b):z for b,z in enumerate(p) if z})
    return ans

def specialize(f,k,m):
    D = max(a*k+b for a,b in f)
    p = [0]*(D+1)
    for (a,b),z in f.items():
        p[a*k+b] += z
    for _ in range(m):
        p = list(accumulate(p))
        assert not p[-1], ("inexact division",k,m)
        p.pop()
    return p

def diffs(v):
    while v:
        yield v[0]
        v = [y-x for x,y in zip(v,v[1:])]

def certify(f,m):
    A = max(a for a,b in f)
    B = max(b for a,b in f)
    K = B+1
    H = {}
    checked = 0
    for k in range(1,K+m):
        p = specialize(f,k,m)
        if min(p) < 0:
            d = next(i for i,v in enumerate(p) if v<0)
            return ("negative",k,d,p[d])
        if k < K:
            checked += len(p)
        else:
            H[k] = p+[0]*(A*k+B+1-len(p))
    # Divisibility at t=1 to order m holds for all k: each derivative
    # of order j<m is polynomial in k of degree <=j, tested at m points.
    for a in range(A+1):
        for u in range(B+1):
            if min(diffs([H[k][a*k+u] for k in range(K,K+m)])) < 0:
                return ("mixed line",a,u)
    for a in range(A):
        g = [[H[K+x+y][a*(K+x+y)+B+x] for y in range(m-x)] for x in range(m)]
        while g:
            if min(diffs(g[0])) < 0:
                return ("mixed gap",a)
            g = [[v-u for u,v in zip(row,nxt)] for row,nxt in zip(g,g[1:])]
    return ("pass",checked,(A+1)*(B+1),A)

def run(r):
    start = monotonic()
    n = 6*r
    fs = pieri(r)
    print("Pieri complete; column control exact",r,4*r,
          "seconds",round(monotonic()-start,2),flush=True)
    stats = Counter()
    for s,f in enumerate(fs[1:],1):
        g = remove_factorials(f,s,n)
        result = certify(g,s)
        mode = "reduced"
        if result[0] != "pass":
            print("reduced obstruction only",r,s,result,flush=True)
            result = certify(f,n)
            mode = "full"
        if result[0] != "pass":
            print("FULL result",r,s,result,flush=True)
            return False
        for name,value in zip(("finite entries","lines","gaps"),result[1:]):
            stats[mode+" "+name] += value
        print("all k",r,s,mode,"q/t ranges of reduced numerator",
              [(min(p),max(p)) for p in zip(*g)],flush=True)
        if s == 3*r-1:
            for k in (2,2*r+1):
                p = specialize(f,k,n)
                nz = [i for i,z in enumerate(p) if z]
                lo,hi = nz[0],nz[-1]
                print("full sample",r,s,k,"support",lo,hi,
                      "holes",hi-lo+1-len(nz),"edges",p[lo:lo+3],p[hi-2:hi+1],
                      "middle",p[(lo+hi)//2],flush=True)
    strip.cache_clear()
    print("DONE",r,dict(stats),"seconds",round(monotonic()-start,2),flush=True)
    return True

start = monotonic()
if run(5) and monotonic()-start < 55:
    run(6)
```
