```python
from math import comb
from functools import cache
from itertools import product, combinations_with_replacement
from fractions import Fraction

@cache
def L(m, r):
    if r < 0:
        return 0
    if r >= m:
        return 1 << m
    term = total = 1
    for j in range(1, r + 1):
        term = term * (m + 1 - j) // j
        total += term
    return total

@cache
def H(m, d):
    if d < 0:
        return 0
    return 2 * L(m - 1, d // 2) if d % 2 else L(m, d // 2)

def katona_row(t, end):
    row = [0] * (end + 1)
    for m in range(t, end + 1):
        if m == t:
            row[m] = 1
        elif (m - t) % 2:
            row[m] = 2 * row[m - 1]
        else:
            r = (m - t) // 2
            row[m] = 4 * row[m - 2] + (t - 1) * comb(m - 1, r) // (m - 1)
    return row

@cache
def benchmark(n, p, q):
    A = katona_row(p, n - q)
    B = A if p == q else katona_row(q, n - p)
    scores = [A[m] * B[n - m] for m in range(p, n - q + 1)]
    v = max(scores)
    return v, tuple(m for m, z in enumerate(scores, p) if z == v)

for t in range(1, 10):
    row = katona_row(t, 35)
    assert all(row[m] == H(m, m-t) for m in range(t, 36))

def count(a, c, b, D, E):
    return sum(comb(c, i) * H(a, D[i]) * H(b, E[c-i]) for i in range(c+1))

def pair_certificate(p, q, a, c, b, D, E):
    cert = []
    for i, j in combinations_with_replacement(range(c + 1), 2):
        u, v, w, z = D[i], D[j], E[c-i], E[c-j]
        if min(u, v, w, z) < 0:
            continue
        ones = max(0, a - (u + v + 1)//2) + max(0, i+j-c)
        zeros = max(0, b - (w + z + 1)//2) + max(0, c-i-j)
        assert ones >= p and zeros >= q, (i, j, ones, zeros, D, E)
        cert.append((i, j, ones, zeros))
    return cert

def reflected(p, q, a, c, b, trace=False):
    s, t = a - p, b - q
    prev = None
    parents = {}
    for i in range(c//2, -1, -1):
        j = c-i
        R = range(j-i+1)
        W = comb(c, i)
        cur = {}
        for x in R:
            for y in R:
                v = H(a, s-x) * H(b, t+y)
                if i < j:
                    v += H(a, s+x) * H(b, t-y)
                v *= W
                if prev is not None:
                    # At rank i+1, each offset is 0, 1, or 2 less.
                    keys = ((u, w) for u in range(max(0,x-2), min(x,j-i-2)+1)
                                   for w in range(max(0,y-2), min(y,j-i-2)+1))
                    k = max(keys, key=prev.__getitem__)
                    v += prev[k]
                    if trace:
                        parents[i, x, y] = k
                cur[x, y] = v
        prev = cur
    k = max(prev, key=prev.__getitem__)
    best = prev[k]
    both = max((v for (x,y),v in prev.items() if x and y), default=0)
    if not trace:
        return best, both
    D, E = [None]*(c+1), [None]*(c+1)
    for i in range(c//2+1):
        x, y = k
        D[i], D[c-i] = s-x, s+x
        E[i], E[c-i] = t-y, t+y
        if i < c//2:
            k = parents[i, x, y]
    assert count(a,c,b,D,E) == best
    return best, both, D, E

def show_ref(p,q,a,c,b):
    v, both, D, E = reflected(p,q,a,c,b,True)
    B, splits = benchmark(a+b+c,p,q)
    cert = pair_certificate(p,q,a,c,b,D,E)
    print("REF (p,q,a,c,b)", (p,q,a,c,b), "best",v,"Bcount",B,
          "optimal product X sizes",splits,"gap",B-v,"best both varying",both,
          "D",D,"E",E,"rank minima",
          (min(z[2] for z in cert), min(z[3] for z in cert)), flush=True)

show_ref(4,4,30,9,30)

# Non-reflected three-bit variant. Enumerate all undominated radius
# choices with the prescribed parity, not just a guessed staircase.
def marked_profiles(t):
    m, s = 2*t-1, t-1
    parity = (0,0,1,1)
    def floor_parity(v,i):
        return v - (v-parity[i])%2
    def lim(i,j):
        return 2*(s + max(0,i+j-3))
    cap = [floor_parity(lim(i,i)//2,i) for i in range(4)]
    # Any smaller entry can be raised to lo[i] even if every other
    # entry is at its individual cap. This also dominates empty fibers.
    lo = [floor_parity(min([cap[i]]+[lim(i,j)-cap[j] for j in range(4) if j!=i]),i)
          for i in range(4)]
    assert min(lo) >= 0 and max(cap) < m
    valid = [P for P in product(*(range(lo[i],cap[i]+1,2) for i in range(4)))
             if all(P[i]+P[j] <= lim(i,j)
                    for i,j in combinations_with_replacement(range(4),2))]
    return [P for P in valid if not any(Q != P and all(x<=y for x,y in zip(P,Q)) for Q in valid)]

def majority(t):
    m = 2*t-1
    profiles = marked_profiles(t)
    v,D,E = max((count(m,3,m,D,E),D,E) for D in profiles for E in profiles)
    cert = pair_certificate(t,t,m,3,m,D,E)
    assert len(cert) == 10
    B,splits = benchmark(2*m+3,t,t)
    return v,B,D,E,cert,splits,len(profiles)

ratios = []
for t in [*range(64,161),192,255,256,511,512,1024]:
    v,B,D,E,cert,splits,np = majority(t)
    ratios.append((Fraction(v,B),t))
    if t in (64,65) or v>B:
        print("MAJ",t,"best",v,"Bcount",B,"optimal product X sizes",splits,
              "D",D,"E",E,"nondominated profiles per side",np,
              "ten (i,j,min intersection,min common omissions)",cert,flush=True)
    if v>B:
        raise SystemExit
print("MAJ tested",len(ratios),"ties",sum(r==1 for r,t in ratios),
      "largest ratio at t",max(ratios)[1],
      "ratios (t, floor(10^9 F/B))",[(t,int(r*10**9)) for r,t in ratios if t in (64,65,128,129,255,256,511,512,1024)],
      flush=True)

# Compare every private split up to exchange symmetry, including a<p.
# Both-varying scores distinguish a genuinely shared rank from simply
# allocating all shared bits to one side.
for n,p,q,C in [(69,4,4,19),(45,2,7,13),(65,8,12,13),(97,24,24,17),(129,32,32,15)]:
    B,_ = benchmark(n,p,q)
    ties = total = 0
    best_both = (-1,None)
    for c in range(1,C+1):
        for a in range(1, (n-c)//2+1 if p==q else n-c):
            b = n-c-a
            v,both = reflected(p,q,a,c,b)
            total += 1
            ties += v==B
            if both > best_both[0]:
                best_both = both,(a,c,b)
            if v>B:
                show_ref(p,q,a,c,b)
                raise SystemExit
    print("GRID (n,p,q,cmax)",(n,p,q,C),"splits",total,"ties",ties,
          "Bcount",B,"best both varying and split",best_both,flush=True)
```
