```python
import os
os.environ["OPENBLAS_NUM_THREADS"] = os.environ["OMP_NUM_THREADS"] = "1"
import time, math
from functools import lru_cache
import numpy as np
from scipy.linalg import eigvalsh

start = time.monotonic()
B = 432
D = 1 << B
D2 = D * D
orders = range(21, 200)

# Generic adjacency Sturm count. Eliminate the positive leaf pivots, then
# take sign variations of successive leading minors on the spine.
def sturm(h, den, leaves):
    prev, cur, scale, last, changes = 0, 1, 1, 1, 0
    dd = den * den
    for c in leaves:
        t = h if c else 1
        diag = h*h-c*dd if c else h
        prev, cur = cur, diag*cur - dd*t*scale*prev
        scale = t
        if cur:
            sign = 1 if cur > 0 else -1
            changes += sign != last
            last = sign
    return changes if cur else -1

# a=0 denotes a comet with b leaves per hub; a>0 denotes a d=1
# split. S is the number of edges between the two inner hubs.
def generic(a, b, S):
    L = S + (2 if a else 0)
    leaves = [0]*(L+1)
    if a:
        leaves[0] = leaves[-1] = a
        leaves[1] = leaves[-2] = b
    else:
        leaves[0] = leaves[-1] = b
    n = L+1+sum(leaves)
    if not a and b <= 1:
        approx = [2*math.cos(j*math.pi/(n+1)) for j in (1, 2)]
    elif not a and b == 2:
        approx = [2, 2*math.cos(math.pi/(n-3))]
    else:
        # Only used to propose endpoints, never to accept them.
        m = L+1+sum(c>0 for c in leaves)
        A = np.zeros((m, m))
        for i in range(L):
            A[i, i+1] = A[i+1, i] = 1
        j = L+1
        for i, c in enumerate(leaves):
            if c:
                A[i, j] = A[j, i] = math.sqrt(c)
                j += 1
        approx = eigvalsh(A, subset_by_index=[m-2,m-1])[::-1]
    den = 1 << 38
    out = []
    for rank, x in enumerate(approx, 1):
        m = round(x*den)
        r = 2
        while not (sturm(m-r, den, leaves) == rank and
                   sturm(m+r, den, leaves) == rank-1):
            r *= 2
            assert r < den//100
        out.append(((m-r)*(D//den), (m+r)*(D//den)))
    return tuple(out)

# Above max(2,sqrt(a)), the remaining pivots are just the two
# reflection channels. Their signs give the exact negative inertia.
# Write x=q+1/q and u=q^2. The center-path response is
# (q+s*q^(S-1))/(1+s*q^S), for reflection sign s=+1 or -1.
# At d=1 the outward response is x/(x^2-a); the b leaves give b/x.
# The resulting scalar pivot has sign f - s*q^S*h.
def terms(i, a, b):
    u = i*i
    p = D2+u
    if a:
        e = p*p - a*u*D2
        if e <= 0:
            return None
        f = ((p-b*u)*e-p*p*u) << (2*B)
        return f, (D2-u)*p*e-f
    f = (p-b*u) << (2*B)
    return f, (D2-u)*p-f

@lru_cache(None)
def infinite(a, b):
    if not a:
        i = math.isqrt(D2//(b-1))
    else:
        l, r = 0, D
        while r-l > 1:
            m = (l+r)//2
            u, p = m*m, D2+m*m
            e = p*p-a*u*D2
            if e > 0 and (p-b*u)*e > p*p*u:
                l = m
            else:
                r = m
        i = l
    q = i/D
    u, p = q*q, 1+q*q
    if a:
        e = p*p-a*u
        deriv = (1-b)*e+(p-b*u)*(2*p-a)-2*p*u-p*p
    else:
        e, deriv = 1, 1-b
    # Predictor only. Both endpoints will undergo exact sign tests.
    return i, q, (1-u)*p*e/(-2*q*deriv)

def power_lower(i, S):
    # Repeated downward-rounded multiplication: total error <= S/D.
    v, t = D, S
    while t:
        if t & 1:
            v = (v*i) >> B
        t >>= 1
        if t:
            i = (i*i) >> B
    return v

def isolate(a, b, S):
    if (not a and (b <= 2 or (2-b)*S+4 >= 0)) or (
        a and a < 4 and ((2-b)*(4-a)-4)*S+4*(4-a) >= 0):
        return generic(a, b, S)
    center, q, coef = infinite(a, b)
    step = max(1, round(D*coef*q**S))

    def positive(i, s):
        z = terms(i, a, b)
        if z is None:
            return False  # below an eliminated pole, hence below this root
        f, h = z
        k = s*h
        diff = (f << B)-k*power_lower(i, S)
        if abs(diff) > abs(k)*S:
            return diff > 0
        return (f << (B*S)) > k*pow(i, S)

    out = []
    for s in (1, -1):
        g = max(1, min(D-1, center-s*step))
        w = max(4, step//4096)
        lo, hi = max(0, g-w), min(D, g+w)
        r = w
        while lo and not positive(lo, s):
            r *= 4
            lo = max(0, g-r)
        r = w
        while hi < D and positive(hi, s):
            r *= 4
            hi = min(D, g+r)
        while (not lo or hi == D or terms(hi,a,b) is None or
               hi-lo > max(8, abs((lo+hi)//2-center)//1024)):
            m = (lo+hi)//2
            assert lo < m < hi
            if positive(m, s):
                lo = m
            else:
                hi = m
        # q -> x is decreasing; round the rational endpoints outwards.
        out.append((hi+D2//hi, lo+(D2+lo-1)//lo))
    assert out[0][0] > out[1][1]
    return tuple(out)

def gap(I):
    (l1,u1),(l2,u2) = I
    return l1-u2, u1-l2

comets, best, jobs = {}, {}, []
for n in orders:
    gs = []
    for j in range((n-2)//2+1):
        I = isolate(0, j, n-2*j-1)
        comets[n,j] = I
        gs.append(gap(I))
    best[n] = min(l for l,u in gs), min(u for l,u in gs)
    for t in range(2, (n-4)//2+1):
        # The two limits of this split are the j=t and j=t+1 comets.
        priority = max(gs[t][1], gs[t+1][1])/best[n][0]
        jobs.append((priority, n, t))

print("comets isolated:", len(comets), "time:", round(time.monotonic()-start,1),
      flush=True)
total = sum(t-1 for _,n,t in jobs)
seen = unresolved = 0
byorder = dict.fromkeys(orders, 0)
closest = None
min_lower = None
for _, n, t in sorted(jobs):
    if time.monotonic()-start > 284:
        break
    L = n-1-2*t
    for a in sorted(range(1,t), key=lambda a:min(a,t-a)):
        b = t-a
        I = isolate(a,b,L-2)
        gl, gu = gap(I)
        bl, bu = best[n]
        seen += 1
        byorder[n] += 1
        if min_lower is None or gl*min_lower[1] < bu*min_lower[0]:
            min_lower = gl, bu
        if closest is None or gu*closest[1] < bl*closest[0]:
            closest = gu, bl, n, L, a, b, I
        if gu < bl:
            print("WIN n,L,a,b,d =", (n,L,a,b,1), "denominator", D)
            print("split eigenvalue endpoints", I)
            for j in range((n-2)//2+1):
                print("comet", j, comets[n,j])
            raise SystemExit
        if gl <= bu:
            if unresolved < 10:
                print("OVERLAP", (n,L,a,b,1), gl,gu,bl,bu, flush=True)
            unresolved += 1

gu,bl,n,L,a,b,I = closest
j = min(range((n-2)//2+1), key=lambda j:gap(comets[n,j])[1])
print("d=1 tuples tested / total:", seen, total, "overlaps:", unresolved)
print("orders with complete d=1 coverage:",
      [n for n in orders if byorder[n] == math.comb((n-4)//2,2)])
print("minimum split / best comet ratio is between these integers / 10^6:",
      min_lower[0]*10**6//min_lower[1], (gu*10**6+bl-1)//bl)
print("smallest certified upper ratio: n,L,a,b,d,j =", (n,L,a,b,1,j))
print("split and comparator eigenvalue intervals, denominator 2^432:", I, comets[n,j])
print("elapsed", round(time.monotonic()-start,1))
```
