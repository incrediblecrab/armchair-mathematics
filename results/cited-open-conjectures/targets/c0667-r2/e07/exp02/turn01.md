```python
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import sqrt
from time import monotonic
import numpy as np

start = monotonic()
D, F = 1 << 32, 1 << 48
B = 1 << 28
MASK = B - 1

# Pack the matching polynomial sum_j m_j t^j at t=B. No carries:
# every tree used has at most 25 edges, hence fewer than B edge subsets.
def rooted(children):
    p, e = 1, 0
    for m, r in children:
        p, e = p*m, e*m + p*r
    return p + B*e, p

kids, M, minor, size = [()], [1], [1], [0]
levels = {}
def forests(total, first=1):
    if total == 0:
        yield ()
        return
    for s in range(size[first] if first < len(size) else 1, total+1):
        if 0 < total-s < s:
            continue
        rng = levels[s]
        for i in range(max(first, rng.start), rng.stop):
            if s == total:
                yield (i,)
            else:
                for rest in forests(total-s, i):
                    yield (i,) + rest

for s in range(1, 17):
    begin = len(kids)
    for ch in forests(s-1):
        m, r = rooted((M[i], minor[i]) for i in ch)
        kids.append(ch); M.append(m); minor.append(r); size.append(s)
    levels[s] = range(begin, len(kids))
assert [len(levels[s]) for s in (14,15,16)] == [32973,87811,235381]

def shape(i):
    return '(' + ''.join(shape(j) for j in kids[i]) + ')'

@lru_cache(32768)
def scaled(m, scale):
    # For positive x, chi(x) has the sign of q(x^2),
    # q(y)=y^k-m1*y^(k-1)+... . Return coefficients scaled
    # so Horner at t^2 tests x=t/scale with integer arithmetic.
    a, f = [], 1
    while m:
        a.append((m & MASK)*f)
        m >>= 28
        f *= -scale*scale
    return tuple(a)

def ev(c, y):
    p = 0
    for v in c:
        p = p*y + v
    return p

def nge(c, t):
    # Number of positive eigenvalues >= t/scale. The roots of q
    # are all positive and real, so Descartes after translation is exact.
    if t <= 0:
        return len(c)-1
    y, row = t*t, list(c)
    last = changes = zeros = 0
    while row:
        v = 0
        for j, a in enumerate(row):
            v = v*y + a
            row[j] = v
        row.pop()
        if v:
            sign = 1 if v > 0 else -1
            changes += bool(last and last != sign)
            last = sign
        elif not last:
            zeros += 1
    return changes + zeros

@lru_cache(32768)
def hints(m):
    # Only proposes a starting point. Both bracket endpoints are
    # established by exact counts, regardless of the quality of the hint.
    ys = sorted(np.roots(scaled(m, 1)).real, reverse=True)
    return tuple(sqrt(max(0., y)) for y in ys)

@lru_cache(65536)
def floorroot(m, scale, j=1):
    c = scaled(m, scale)
    assert 1 <= j < len(c)
    a = int(hints(m)[j-1]*scale)
    step = 1
    if nge(c, a) >= j:
        lo = a
        while nge(c, a+step) >= j:
            lo = a+step
            step *= 2
        hi = a+step
    else:
        hi = a
        while nge(c, a-step) < j:
            hi = a-step
            step *= 2
        lo = max(0, a-step)
    while hi-lo > 1:
        t = (lo+hi)//2
        if nge(c, t) >= j:
            lo = t
        else:
            hi = t
    return lo

def gapcert(m):
    a, b = floorroot(m, F, 1), floorroot(m, F, 2)
    return a-b-1, a-b+1, a, b

def comet(n, k):
    h = rooted([(1,1)]*k)
    for _ in range(n-2*k-2):
        h = rooted([h])
    return rooted([h]+[(1,1)]*k)[0]

cut = {}
for n in (25,26):
    comets = [(k, gapcert(comet(n,k))) for k in range((n-2)//2+1)]
    k, cert = min(comets, key=lambda a:a[1][1])
    other = min(c[0] for j,c in comets if j != k)
    assert cert[1] < other
    cut[n] = (cert[1]*D + F-1)//F
    print("COMET n,k,Fgap(lo,hi),Frho1floor,Frho2floor,other_gap_lower,cut/D:",
          n,k,*cert,other,cut[n], flush=True)

hs = {d: [h for h in levels[d+4] if len(kids[h]) == d-1
          and sum(size[i]>1 for i in kids[h]) >= 2] for d in (6,7)}
assert all(len(v)==10 for v in hs.values())
print("SHORT HUBS (parentheses delimit each vertex and its children):",
      {d:[shape(h) for h in hs[d]] for d in hs}, flush=True)

def leaf_survives(i, w):
    # rho(A+) <= rho(A)+w/D. At either probe we are above rho(A);
    # interlacing makes the sign of chi_A+ a Perron-root test.
    scale = D
    mp = M[i]+B*minor[i]
    while True:
        t = floorroot(M[i], scale) + w*(scale//D)
        c = scaled(mp, scale)
        if ev(c, (t+1)**2) < 0:
            return False
        if ev(c, t*t) >= 0:
            return True
        # A noninteger rational cannot equal a difference of algebraic integers.
        scale *= 1 << 24

def det(m, order, t):
    c = scaled(m, D)
    return ev(c, t*t) * t**(order-2*(len(c)-1))

@lru_cache(8192)
def shorts(d, t):
    return [(det(M[h],d+4,t), D*D*det(minor[h],d+3,t)) for h in hs[d]]

def joined_dets(i, d, t):
    a, r = det(M[i],size[i],t), det(minor[i],size[i]-1,t)
    return [a*h-r*s for h,s in shorts(d,t)]

def scan(n, d, ids, state, extra_leaf_screen):
    calls = leaves_out = tests = 0
    for i in ids:
        b = floorroot(M[i],D)
        if state["hi"] is None:
            possible = list(range(10))
        else:
            w = (state["hi"]*D + F-1)//F
            high, low = b+1+w, b-w
            if extra_leaf_screen and ev(scaled(M[i]+B*minor[i],D),high*high)<0:
                leaves_out += 1
                continue
            # At high, hub deletion has no eigenvalues above threshold.
            # Negative determinant implies lambda1>high/D, while lambda2<=(b+1)/D.
            tests += 10
            possible = [j for j,v in enumerate(joined_dets(i,d,high)) if v>=0]
            if possible and low>2*D and nge(scaled(M[i],D),low)==1:
                # At low, hub deletion has at most one eigenvalue above threshold.
                # Negative determinant then proves exactly one for the joined tree.
                vals = joined_dets(i,d,low)
                possible = [j for j in possible if vals[j]>=0]
        for j in possible:
            h = hs[d][j]
            m = M[i]*M[h] + B*minor[i]*minor[h]
            lo,hi,a,b2 = gapcert(m)
            calls += 1
            if state["hi"] is None or hi < state["hi"]:
                state["hi"] = hi
                state["ties"] = [rec for rec in state["ties"] if rec[0]>=0 and rec[0]<=hi]
            if lo <= state["hi"]:
                state["ties"].append((lo,hi,a,b2,i,h,m))
    return leaves_out,tests,calls

def result(label,n,d,state):
    ties = state["ties"]
    print(label,n,d,"min_Fgap_bounds",min(r[0] for r in ties),state["hi"],
          "attaining_or_unseparated",len(ties),"distinct_polys",len({r[-1] for r in ties}),
          "first_certificates (Frho1floor,Frho2floor,A-ID,H-ID,A-shape,H-shape):",
          [(r[2],r[3],r[4],r[5],shape(r[4]),shape(r[5])) for r in ties[:3]],
          "seconds",round(monotonic()-start,1),flush=True)

work = {}
for n,d in ((25,7),(25,6),(26,7),(26,6)):
    order = n-d-4
    keep, reject, small = [], [], 0
    bits = bytearray()
    for i in levels[order]:
        b = floorroot(M[i],D)
        if b <= 2*D and ev(scaled(M[i],D),(2*D)**2)==0 and b==2*D:
            # At these orders Lemma 5.1 separates radii >2 from 2.
            small += 1
            bits.append(0)
        elif b < 2*D:
            small += 1
            bits.append(0)
        elif leaf_survives(i,cut[n]):
            keep.append(i); bits.append(1)
        else:
            reject.append(i); bits.append(0)
    print("LEAF n,d,order,total,rho<=2,rejected,survived:",n,d,order,len(bits),
          small,len(reject),len(keep),"survivors_by_root_degree",
          sorted(Counter(len(kids[i]) for i in keep).items()),
          "SHA256(one byte per ID in generation order)",sha256(bits).hexdigest(),flush=True)
    assert keep
    state = {"hi":None,"ties":[]}
    print("RESTORED screen counters",scan(n,d,keep,state,False),flush=True)
    result("SURVIVOR MINIMUM",n,d,state)
    work[n,d] = reject,state

# A comet-sized one-leaf screen suffices to exclude a counterexample,
# but not to identify the actual sector minimum. Recheck its rejects
# against the larger incumbent from restored trees.
for (n,d),(reject,state) in work.items():
    assert 4*state["hi"] < F  # rho(A)<=2 gives g>=sqrt(d)-2>1/4
    print("REJECT RECHECK counters",n,d,scan(n,d,reject,state,True),flush=True)
    result("FULL SECTOR MINIMUM",n,d,state)
```
