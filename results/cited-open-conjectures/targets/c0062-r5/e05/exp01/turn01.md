```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate, product
from math import comb, factorial, prod
from time import monotonic

start = monotonic()
RAW, REF = 120, 256

def unpack(v, bits):
    if v < 0:
        return [-c for c in unpack(-v, bits)]
    base = 1 << bits
    out = []
    while v:
        c = v & (base - 1)
        if c >= base // 2:
            c -= base
        out.append(c)
        v = (v - c) >> bits
    return out or [0]

def pack(p, bits):
    v = 0
    for c in reversed(p):
        v = (v << bits) + c
    return v

@cache
def gaussian(n, j, bits):
    if not 0 <= j <= n:
        return 0
    j = min(j, n-j)
    if not j:
        return 1
    return gaussian(n-1, j, bits) + (gaussian(n-1, j-1, bits) << (bits*(n-j)))

def times_qint(p, m):
    a = p + [0]*m
    for i, c in enumerate(p):
        a[i+m] -= c
    return list(accumulate(a))[:-1]

def divide_qint(p, m):
    a = p + [0]
    for i in range(len(a)-1, 0, -1):
        a[i] -= a[i-1]
    for i in range(m, len(a)):
        a[i] += a[i-m]
    assert len(a) > m and not any(a[-m:]), ("inexact q-integer division", m)
    return a[:-m]

def partitions(n, r, cap=None):
    cap = min(n, n if cap is None else cap)
    if r == 1:
        if n <= cap:
            yield (n,)
        return
    for a in range(cap, (n+r-1)//r-1, -1):
        for tail in partitions(n-a, r-1, a):
            yield (a,) + tail

def conjugate(nu):
    return tuple(sum(x >= j for x in nu) for j in range(1, nu[0]+1))

@cache
def branches(nu):
    by_loss = defaultdict(list)
    for eta in product(*(range(b, a+1) for a,b in zip(nu, nu[1:]))):
        weight = prod(gaussian(a-b, a-c, RAW) for a,b,c in zip(nu, nu[1:], eta))
        by_loss[sum(nu)-sum(eta)].append((eta, weight))
    return by_loss

@cache
def whittaker(nu, beta):
    if nu == beta:
        return 1
    if any(a < b for a,b in zip(accumulate(nu), accumulate(beta))):
        return 0
    return sum(w*c for eta,w in branches(nu).get(beta[0], ())
               if (c := whittaker(eta, beta[1:])))

@cache
def delta(r, k):
    radius = (r-1)*k
    stride = 2*radius+1
    axes = [stride**i for i in range(r-1)] + [0]
    d = {0: 1}
    for h in range(k):
        for i,j in product(range(r), repeat=2):
            if i == j:
                continue
            shift = axes[i]-axes[j]
            e = d.copy()
            for u,v in d.items():
                e[u+shift] = e.get(u+shift, 0) - (v << (RAW*h))
            d = {u:v for u,v in e.items() if v}
    # Exact CT normalization, independently in factored form.
    assert d[0] == factorial(r)*prod(
        gaussian(k*(a+1)-1, k-1, RAW) for a in range(r))
    return axes, d

def quotient(numer, r, s, k):
    f = factorial(r)
    p = unpack(numer, RAW)
    assert all(c % f == 0 for c in p)
    p = [c//f for c in p]
    # H / (CT[Delta]/r!) as a ratio of products of [m]_t.
    ex = Counter()
    for a in range(r):
        for j in range(1, s+1):
            ex[k*a+j] += 1
        for j in range(1, k):
            ex[k*a+j] -= 1
            ex[j] += 1
    for m,h in ex.items():
        if m > 1:
            for _ in range(h):
                p = times_qint(p, m)
    for m,h in ex.items():
        if m > 1:
            for _ in range(-h):
                p = divide_qint(p, m)
    return p

# Independent original-direction computation: vertical Pieri at (t^k,t)
# and at (0,t). Cleared identities are certified over Z[t], not just at
# the integer used to pack polynomials.
@cache
def strips(sig, h):
    mult = Counter(sig)
    items = sorted(mult)
    out = []
    for inc in product(*(range(min(h, mult[j])+1) for j in items)):
        newrows = h-sum(inc)
        if newrows < 0:
            continue
        v = [1]*newrows
        for j,b in zip(items, inc):
            v += [j]*(mult[j]-b) + [j+1]*b
        out.append(tuple(sorted(v, reverse=True)))
    return tuple(out)

@cache
def hl_pieri(sig, tau):
    v = w = 1
    for j,m in Counter(tau).items():
        b = sum(x >= j for x in tau)-sum(x >= j for x in sig)
        v *= gaussian(m, b, REF)
        w *= comb(m, b)
    return v,w

@cache
def ref_qint(m):
    return sum(1 << (REF*i) for i in range(m))

def scalar(ex):
    return (prod(ref_qint(m)**h for m,h in ex.items() if h),
            prod(m**h for m,h in ex.items() if h))

def pieri_reference(k):
    @cache
    def hooks(lam):
        return Counter(k*(a-j)+sum(x >= j for x in lam[i+1:])+1
                       for i,a in enumerate(lam) for j in range(1,a+1))

    @cache
    def row(lam):
        if not lam:
            return {(): (1,1)}
        h = lam.count(lam[0])
        sig = tuple(a-(i<h) for i,a in enumerate(lam) if a-(i<h))
        f0 = hooks(lam).copy()
        f0.subtract(hooks(sig))
        factors = {None: f0}
        for tau in strips(sig,h):
            if tau == lam:
                continue
            f = hooks(lam).copy()
            f.subtract(hooks(tau))
            changed = {i for i,a in enumerate(tau) if i >= len(sig) or a != sig[i]}
            cols = {tau[i] for i in changed}
            for i,a in enumerate(sig):
                if i in changed:
                    continue
                for j in cols:
                    if j <= a:
                        arm = a-j
                        lo = sum(x >= j for x in sig[i+1:])
                        ln = sum(x >= j for x in tau[i+1:])
                        f[k*arm+ln+1] += 1
                        f[k*(arm+1)+ln] -= 1
                        f[k*arm+lo+1] -= 1
                        f[k*(arm+1)+lo] += 1
            factors[tau] = f
        den = Counter()
        for f in factors.values():
            f.pop(1, None)
            for m,u in f.items():
                den[m] = max(den[m], -u)
        dv,dm = scalar(den)
        rhs = defaultdict(int)
        norm = defaultdict(int)
        for tau,f in factors.items():
            f.update(den)
            assert all(x >= 0 for x in f.values())
            v,w = scalar(f)
            if tau is None:
                for eta,(x,y) in row(sig).items():
                    for mu in strips(eta,h):
                        g,b = hl_pieri(eta,mu)
                        rhs[mu] += v*g*x
                        norm[mu] += w*b*y
            else:
                for mu,(x,y) in row(tau).items():
                    rhs[mu] -= v*x
                    norm[mu] += w*y
        out = {}
        for mu,z in rhs.items():
            u,rem = divmod(z,dv)
            assert not rem, (lam,mu,k,"Pieri division")
            mass = sum(map(abs,unpack(u,REF)))
            # The discrepancy polynomial vanishes at 2^REF and has every
            # coefficient strictly smaller in absolute value than 2^REF.
            assert dm*mass+norm[mu] < 1 << REF
            if u:
                out[mu] = u,mass
        return out
    return row

def scan(r,s,ks,ref=None):
    n = r*s
    shapes = list(partitions(n,r))
    # ||W_nu Delta||_1 <= r^n * 2^(kr(r-1)): at t=1, W_nu=e_{nu'}.
    assert r**n << (max(ks)*r*(r-1)) < 1 << (RAW-1)
    weights = {}
    factors = {}
    for k in ks:
        axes,d = delta(r,k)
        wt = {}
        for beta in shapes:
            if max(abs(x-s) for x in beta) <= (r-1)*k:
                x = d.get(sum((s-b)*a for b,a in zip(beta,axes)),0)
                if x:
                    orbit = factorial(r)//prod(factorial(m) for m in Counter(beta).values())
                    wt[beta] = x*orbit
        weights[k] = wt
        p = [1]
        for a in range(r):
            for j in range(1,s+1):
                p = times_qint(p,k*a+j)
        factors[k] = p

    needed = set().union(*(w.keys() for w in weights.values()))
    qfact = [1]
    for j in range(2,n+1):
        qfact = times_qint(qfact,j)
    stats = {k: Counter() for k in ks}
    samples = {}
    for nu in shapes:
        mu = conjugate(nu)
        wc = {b:v for b in needed if (v := whittaker(nu,b))}
        for k in ks:
            numerator = sum(v*weights[k].get(b,0) for b,v in wc.items())
            p = quotient(numerator,r,s,k)
            if ref is not None:
                assert pack(p,REF) == ref.get(mu,(0,0))[0], (r,s,k,mu,"Pieri mismatch")
                assert sum(map(abs,p)) < 1 << (REF-1)
            if nu == (s,)*r:
                assert p == factors[k]
            if nu[0] == n:
                assert p == [0]*(k*s*comb(r,2)) + qfact
            st = stats[k]
            st["pairs"] += 1
            st["positive"] += sum(c > 0 for c in p)
            st["negative"] += sum(c < 0 for c in p)
            support = [i for i,c in enumerate(p) if c]
            if not support:
                st["zero_polynomials"] += 1
                continue
            lo,hi = support[0],support[-1]
            st["gap"] += int(hi-lo+1 != len(support))
            st["nonunit_low"] += int(p[lo] != 1)
            st["bad_top"] += int(p[hi] != 1 or hi != k*s*comb(r,2)+sum(comb(a,2) for a in nu))
            st["maxdeg"] = max(st["maxdeg"],hi)
            if min(p) < 0:
                deg = next(i for i,c in enumerate(p) if c < 0)
                print("CANDIDATE",r,s,mu,k,deg,p[deg],flush=True)
            if nu == (2*s,)+(s,)*(r-3)+(s-1,1):
                mid = (lo+hi)//2
                samples[k] = (nu,lo,hi,mid,p[mid])
    whittaker.cache_clear()
    branches.cache_clear()
    return stats,samples

controls = Counter()
for k in (2,3,4):
    reference = pieri_reference(k)
    for r in (3,4):
        for s in range(1,16//r+1):
            st,_ = scan(r,s,[k],reference((r,)*s))
            controls.update({a:b for a,b in st[k].items() if a != "maxdeg"})
    reference.cache_clear()
    print("full polynomial Pieri controls through k =",k,dict(controls),
          "seconds",round(monotonic()-start,1),flush=True)

total = Counter()
for r,ss,ks in [(3,range(6,13),(2,5,8)), (4,(5,6),(2,5))]:
    for s in ss:
        stats,samples = scan(r,s,ks)
        for k,st in stats.items():
            total.update({a:b for a,b in st.items() if a != "maxdeg"})
            print("rectangle",r,s,"k",k,dict(st),
                  "sample (mu',lo,hi,d,c_d)",samples.get(k),flush=True)
        print("elapsed",round(monotonic()-start,1),flush=True)
print("EXTENSION TOTAL",dict(total))
```
