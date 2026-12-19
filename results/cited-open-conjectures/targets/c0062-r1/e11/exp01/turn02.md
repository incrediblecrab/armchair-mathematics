```python
from collections import Counter
from itertools import accumulate
import numpy as np

def family(s):
    mu = tuple(x for x in range(2*s-1, 0, -2) for _ in range(2))
    lam = (mu[0]+1,) + mu[1:-1] + (0,)
    layers = [[((), 0)]]
    for i in range(1, len(mu)):
        b = lam[:i]
        L = [(b, 1)]
        for j, v in enumerate(b):
            if v > (b+(0,))[j+1]:
                L.append((b[:j]+(v-1,)+b[j+1:], 0))
        layers.append(L)
    return lam, mu, layers+[[(lam, 0)]]

def hook(a, i, j):
    u = a[i]-j
    v = sum(x >= j for x in a[i+1:])
    return (u,v+1), (u+1,v)

def branch(a, b):
    C = {j for u,v in zip(a+(0,), b) for j in range(u+1,v+1)}
    e = Counter()
    for i,u in enumerate(a):
        if b[i] == u:
            continue
        for j in range(1,u+1):
            if j not in C:
                h,g = hook(a,i,j)
                H,G = hook(b,i,j)
                e.update((h,G))
                e.subtract((g,H))
    return e

# Axes are q-degree, t-degree. All arithmetic is with Python integers.
def shiftadd(x, a, b, sign):
    A,B = x.shape
    if a < A and b < B:
        src = x[:A-a,:B-b]
        if sign == 1:
            x[a:,b:] += src
        else:
            x[a:,b:] -= src

def binomial(x, a, b, power):
    assert a+b > 0
    for _ in range(max(power,0)):
        shiftadd(x,a,b,-1)
    for _ in range(max(-power,0)):
        u,v = a,b
        while u < x.shape[0] and v < x.shape[1]:
            shiftadd(x,u,v,1)
            u,v = 2*u,2*v

def trim(x):
    i,j = np.nonzero(x)
    return x[:max(i)+1,:max(j)+1].copy()

def numerator(s):
    lam,mu,layers = family(s)
    hooks = [hook(lam,i,j)[0] for i,u in enumerate(lam) for j in range(1,u+1)]
    # B=[P_mu(t)]J_lam(q,t) is polynomial by integral-form integrality
    # and (4.2). Every branching ratio has separate q,t degrees (0,0)
    # at infinity. Delta contributes at most len(mu)-1 to the t-degree.
    A = sum(a for a,b in hooks)
    B = sum(b for a,b in hooks)+len(mu)-1
    one = np.zeros((A+1,B+1), dtype=object)
    one[0,0] = 1
    dp = {((),0):one}
    for layer in layers[1:]:
        nxt = {}
        for b,pb in layer:
            total = np.zeros_like(one)
            for (a,pa),x in dp.items():
                if not all(b[j] >= u >= b[j+1] for j,u in enumerate(a)):
                    continue
                z = x.copy()
                for (u,v),power in branch(a,b).items():
                    binomial(z,u,v,power)
                if pb and not pa:
                    binomial(z,0,1,1)
                    total -= z
                elif pb:
                    total[:,1:] += z[:,:-1]
                else:
                    total += z
            nxt[b,pb] = total
        dp = nxt
    x = dp[lam,0]
    for (a,b),power in Counter(hooks).items():
        binomial(x,a,b,power)
    return trim(x), hooks

def factorout(x, h):
    a,b = h
    A,B = x.shape
    if a >= A or b >= B:
        return None
    y = x.copy()
    binomial(y,a,b,-1)
    if (a and y[A-a:].any()) or (b and y[:,B-b:].any()):
        return None
    return y[:A-a,:B-b].copy()

def putback(x, h):
    a,b = h
    A,B = x.shape
    y = np.zeros((A+a,B+b),dtype=object)
    y[:A,:B] = x
    shiftadd(y,a,b,-1)
    return y

def terms(x):
    return [(int(i),int(j),int(x[i,j])) for i,j in zip(*np.nonzero(x))]

def specialize(ts, m, k):
    d = max(i*k+j for i,j,v in ts)
    p = [0]*(d+1)
    for i,j,v in ts:
        p[i*k+j] += v
    for _ in range(m):
        p = list(accumulate(p))
        assert not p[-1], ("inexact (1-t) division",m,k)
        p.pop()
    return p

def certify(x, m):
    # For k>L, d=hk+r. At fixed r<L this is a degree <=m-1
    # polynomial in k-L-1. Otherwise use x0=r-L, y0=k-1-r.
    I,L = (n-1 for n in x.shape)
    ts = terms(x)
    if m == 0:
        return (min(v for i,j,v in ts)>=0, ("bivariate coefficients",len(ts)))
    samples = {}
    direct = 0
    for k in range(1,L+m+1):
        p = specialize(ts,m,k)
        if min(p,default=0)<0:
            return False, ("negative residual", k, next(d for d,v in enumerate(p) if v<0))
        if k<=L:
            direct += len(p)
        else:
            samples[k] = p
    def val(h,r,k):
        p = samples[k]
        d = h*k+r
        return p[d] if d<len(p) else 0
    def diffs(a):
        return [v-u for u,v in zip(a,a[1:])]
    checks = 0
    for h in range(I+1):
        for r in range(L):
            v = [val(h,r,L+1+i) for i in range(m)]
            while v:
                if v[0]<0:
                    return False, ("fixed-r Newton",h,r,m-len(v),v[0])
                checks += 1
                v = diffs(v)
        rows = [[val(h,L+i,L+1+i+j) for j in range(m-i)] for i in range(m)]
        while rows:
            v = rows[0]
            while v:
                if v[0]<0:
                    return False, ("two-variable Newton",h,m-len(rows),len(rows[0])-len(v),v[0])
                checks += 1
                v = diffs(v)
            rows = [[b-a for a,b in zip(u,v)] for u,v in zip(rows,rows[1:])]
    return True, ("all k", "direct entries",direct,"Newton entries",checks)

audit = {
    3:(46,22432360729),
    4:(112,62907460210138830609031),
    5:(222,58248978539380140811214591649815723331595),
}
for s in (3,4,5):
    x,hooks = numerator(s)
    n = len(hooks)
    ts = terms(x)
    d,v = audit[s]
    assert specialize(ts,n,2)[d] == v
    print("s",s,"B bidegree",tuple(n-1 for n in x.shape),"terms",len(ts),flush=True)
    i0 = min(i for i,j,v in ts)
    j0 = min(j for i,j,v in ts)
    x = x[i0:,j0:].copy()
    removed = []
    order = lambda h:(sum(h), h[0], h[1])
    for h in sorted(hooks,key=order,reverse=True):
        y = factorout(x,h)
        if y is not None:
            x = y
            removed.append(h)
    # Extra binomials need not appear literally among the original hooks.
    candidates = [(a,b) for a in range(2*s+1) for b in range(2*s+1) if a+b]
    for h in sorted(candidates,key=order,reverse=True):
        while len(removed)<n:
            y = factorout(x,h)
            if y is None:
                break
            x = y
            removed.append(h)
    m = n-len(removed)
    print("monomial", (i0,j0),"removed", sorted(Counter(removed).items()),
          "initial residual",x.shape,"m",m,flush=True)
    remaining = sorted(removed,key=order,reverse=True)
    for attempt in range(10):
        if m>18:
            print("stopping before costly chamber scan; no all-k conclusion",flush=True)
            break
        ok, info = certify(x,m)
        print("attempt",attempt,"m",m,"residual shape",x.shape,
              "terms",np.count_nonzero(x),"certified",ok,info,flush=True)
        if ok or not remaining:
            if ok and np.count_nonzero(x)<=65:
                print("certified residual (q-degree,t-degree,coefficient):",terms(x),flush=True)
            break
        h = remaining.pop(0)
        x = putback(x,h)
        m += 1
        print("retaining binomial",h,"in the residual",flush=True)
```
