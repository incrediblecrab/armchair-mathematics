```python
from functools import lru_cache
from fractions import Fraction as F
from math import ceil, floor, isqrt

cache = lru_cache(None)
B = 1 << 96                 # ranked eigenvalue certificates
Q = 1 << 18                 # outward-rounded bucket bounds
Q2 = Q * Q

def up(a, b):
    return -(-a // b)

def sqrt_up(a):
    s = isqrt(a)
    return s + (s*s < a)

# w contains squared off-diagonal weights of a zero-diagonal Jacobi matrix.
# Sign variations count eigenvalues strictly above X/D; internal zeros are skipped.
def above(w, X, D):
    old, cur = 1, X
    last, changes = 1, 0
    DD = D*D
    for s in w:
        if cur:
            sign = 1 if cur > 0 else -1
            changes += sign != last
            last = sign
        old, cur = cur, X*cur - s*DD*old
    if cur:
        changes += (1 if cur > 0 else -1) != last
    return changes

@cache
def ranked(w, j, D):
    lo, hi = 0, 8*D         # all requested roots positive; rho^2 <= 59
    while hi-lo > 1:
        x = (lo+hi)//2
        if above(w, x, D) >= j:
            lo = x
        else:
            hi = x
    return lo               # root in (lo/D, (lo+1)/D]

def joined_weights(n, k, v):
    if k == v == 0:
        return (1,)*(n-1)
    assert min(k, v) >= 1
    return (k,) + (1,)*(n-k-v-1) + (v,)

def gapbox(w, D):
    a, b = ranked(w, 1, D), ranked(w, 2, D)
    return a-b-1, a-b+1

def broom(k, d):
    return (k,) + (1,)*d

def S(d, x):
    a, b = 0, 1
    for _ in range(d):
        a, b = b, x*b-a
    return b

# Order-50 diagnostic: H-p is P_15 plus isolated vertices, hence q^2 < 4;
# exactly one vertex is at distance two. The two attachment distances are 15,14.
D50 = 1 << 84
U50 = F(473520144383+3, D50)
g50 = gapbox(joined_weights(50, 9, 9), D50)
assert F(g50[1], D50) < U50
i = ranked(broom(9, 15), 1, D50)
rl, rh = F(i, D50), F(i+1, D50)

def hub50(x):
    z = (x*x-4)**2
    return z/(2*(z+1))

cl = hub50(rl)/(S(15, rh)*S(14, rh))
ch = hub50(rh)/(S(15, rl)*S(14, rl))
assert cl > U50
print("diagnostic: B50=2^84; gap numerators", g50, "limb root numerators", (i, i+1),
      "1000*(Schur+transfer lower bound)/U50 in",
      (floor(1000*cl/U50), ceil(1000*ch/U50)), flush=True)

cuts = {}
for n in (58, 59, 60):
    boxes = {k: gapbox(joined_weights(n, k, k), B) for k in range((n-2)//2+1)}
    L, H = boxes[10]
    alt, runner = min((v[0], k) for k, v in boxes.items() if k != 10)
    assert H < alt
    cuts[n] = H+1
    assert cuts[n]*Q < B
    print("comets", n, "B=2^96; k=10 gap numerators", (L,H),
          "minimum other lower numerator", alt, "at k", runner,
          "strict cutoff numerator", cuts[n], flush=True)

# A bucket (d,k,t) has h=d+k+1, with k off-path vertices, t not adjacent to p.
# Redirecting any subset of the t parent edges to the Perron maximum p does
# not decrease the Rayleigh quotient on the original Perron vector.
@cache
def broom_bounds(d, k):
    if k <= 2:
        return 0, 2*Q
    z = ranked(broom(k, d), 1, B)
    return z*Q//B, up((z+1)*Q, B)

@cache
def one_defect_cap(d, k):
    # Retain exactly one misplaced edge. Its child is now a leaf; remove it.
    # The base broom has m=k-1 leaves. Reinsert at ANY nonhub vertex, testing
    # positive definiteness by x > R_v(x) for the removed leaf's parent v.
    m = k-1
    w = broom(m, d)
    N = len(w)+1
    def all_below(X):
        pre = [1, X]
        for s in w:
            pre.append(X*pre[-1]-s*Q2*pre[-2])
            if pre[-1] <= 0:
                return False
        det = pre[-1]
        suf = [0]*(N+1)
        suf[N], suf[N-1] = 1, X
        for j in range(N-2, -1, -1):
            suf[j] = X*suf[j+1]-w[j]*Q2*suf[j+2]
        # An individual ordinary leaf has spectral weight 1/m in the
        # combined-leaf direction, with the remaining weight at zero.
        if m*X*X*det <= (m-1)*Q2*det + X*Q2*suf[1]:
            return False
        return all(X*det > Q2*pre[j]*suf[j+1] for j in range(2, N))
    lo, hi = 2*Q, broom_bounds(d,k)[1]
    # hi is already valid for the ORIGINAL bucket, even if a relocated
    # tree has lost the Perron-maximum property at p.
    while hi-lo > 1:
        x = (hi+lo)//2
        if all_below(x):
            hi = x
        else:
            lo = x
    return hi

@cache
def residual(d, t):
    # Upper bound on Q*q^2: total residual edges, or the remaining path
    # with at most t edges outside it (paper, Lemma 4.3).
    edges = t + max(0, d-1)
    return min(edges*Q, 2*Q+sqrt_up((t*t+4)*Q2))

@cache
def bucket(d, k, t):
    if t == 0:
        l, h = broom_bounds(d,k)
        return max(l,2*Q), h
    l = max(2*Q, broom_bounds(d,k-t)[0])
    degree = k-t+int(d>0)
    h = min(degree*Q, one_defect_cap(d,k))
    # Retain j misplaced edges and redirect the others. Even if p ceases to
    # be maximal, the relocated tree contains its incident star. Use (4.8)
    # only if this certified squared-radius lower bound exceeds M.
    for j in range(1, t+1):
        dj = k-j+int(d>0)
        M = residual(d,j)
        if dj*Q > M:
            c = j+int(d>=2)
            y = dj*Q + up(c*Q2, dj*Q-M)
            h = min(h, sqrt_up(y*Q))
    return l, h

@lru_cache(120000)
def Sup(d, X):
    # Ceiling of Q*S_d(X/Q), without rounding inside the recurrence.
    if d == 0:
        return Q
    a, b = 1, X
    for _ in range(1, d):
        a, b = b, X*b-Q2*a
    return up(b*Q, Q**d)

@lru_cache(120000)
def mass(d, k, t, lo, strong):
    h = d+k+1
    a, b = 1, h
    # Universal lower bound (6.5), increasing in r.
    v, w = lo*(lo-Q), 2*Q*((h-1)*Q-lo)
    assert w > 0
    if v*b > a*w:
        a, b = v, w
    if strong:
        z = lo*lo-Q*residual(d,t)
        if z > 0:           # essential: q-upper strictly below r-lower
            c = t+int(d>=2)
            v, w = z*z, 2*(z*z+c*Q2*Q2)
            if v*b > a*w:
                a, b = v, w
    return a, b

def rejects(A, C, lo, hi, u, strong):
    a,b = mass(*A,lo,strong)
    c,e = mass(*C,lo,strong)
    if a*c*(B*Q2)**2 >= b*e*(u*Sup(A[0],hi)*Sup(C[0],hi))**2:
        return True
    if hi-lo <= Q//256:
        return False
    mid = (lo+hi)//2
    # The possible radii differ by < U < 1/Q. The one-tick overlap means
    # both radii belong to at least one of the child intervals.
    return (rejects(A,C,mid,hi,u,strong) and
            rejects(A,C,lo,mid+1,u,strong))

def endpoint_parts(w, X):
    a,b = 1,X
    for s in w:
        a,b = b,X*b-s*B*B*a
    assert b > 0
    return B*a,b            # root resolvent at X/B, attachment = last vertex

def broom_survives(A, C, u):
    d,k,_ = A
    e,v,_ = C
    w1,w2 = broom(k,d),broom(v,e)
    i,j = ranked(w1,1,B),ranked(w2,1,B)
    if abs(i-j)-1 >= u:
        return False
    X = max(min(i,j)+1+u, max(i,j)+2)
    a,b = endpoint_parts(w1,X)
    c,f = endpoint_parts(w2,X)
    return a*c < b*f

for n,u in cuts.items():
    positive_before = 0
    positive_left = []
    broom_cuts = []
    # Lemma 5.1 gives lambda_2>2 for a minimizer. Both witnessing limbs
    # have r >= lambda_2; hence h>=6 and the relocated broom must have k>=3.
    for h in range(6, n//2+1):
        H = n-h
        for d in range(h-3):
            k = h-d-1
            for e in range(d if h==H else 0, H-3):
                v = H-e-1
                top = min(broom_bounds(d,k)[1],broom_bounds(e,v)[1])+1
                if top <= 2*Q:
                    continue
                def cheap(upper):
                    return (B*Q2)**2 >= h*H*(u*Sup(d,upper)*Sup(e,upper))**2
                if cheap(top):
                    continue
                for t in range(k+1):
                    A = (d,k,t)
                    al,ah = bucket(*A)
                    if ah < al or cheap(min(top,ah+1)):
                        continue
                    for s in range(t if h==H and d==e else 0, v+1):
                        C = (e,v,s)
                        bl,bh = bucket(*C)
                        lo,hi = max(2*Q,max(al,bl)-1), min(ah,bh)+1
                        if bh < bl or lo > hi or cheap(hi):
                            continue
                        if rejects(A,C,lo,hi,u,False):
                            continue
                        if t+s:
                            positive_before += 1
                        if rejects(A,C,lo,hi,u,True):
                            continue
                        if t+s:
                            positive_left.append((A,C))
                        elif broom_survives(A,C,u):
                            broom_cuts.append((A,C))
    print("screen",n,"positive bucket pairs before/after Schur mass:",
          positive_before,len(positive_left),"remaining:",positive_left,
          "broom cuts:",broom_cuts,flush=True)
    for k,v in sorted({tuple(sorted((A[1],C[1]))) for A,C in broom_cuts}):
        w = joined_weights(n,k,v)
        i,j = ranked(w,1,B),ranked(w,2,B)
        print("ranked survivor",n,"leaves at ends",(k,v),"spine vertices",n-k-v,
              "B*lambda1 in",(i,i+1),"B*lambda2 in",(j,j+1),
              "B*g in",gapbox(w,B),flush=True)
```
