```python
from functools import cache, lru_cache
from itertools import combinations_with_replacement, permutations, product
from collections import Counter
from math import comb
from fractions import Fraction
import time

start = time.monotonic()
# A page color is (c_i, v_i), where v_i is its order of forward
# difference at n_i=c_i+1 in the multivariate Newton expansion.
C = (1,1,2,2,2)
V = (0,1,0,1,2)
K = 176
Q = 1 << K
assert 2**39 * 45**21 < Q//2

@cache
def selections(s):
    if not s:
        return (((),(),1),)
    h = s.count(s[0])
    x = s[:1]
    return tuple((x*j+a,x*(h-j)+b,comb(h,j)*m)
                 for a,b,m in selections(s[h:]) for j in range(h+1))

@cache
def weight(s,closed):
    w = [1]
    for i in s:
        h = C[i]-closed
        if h<V[i]:
            return ()
        z = [0]*(len(w)+h)
        for j in range(V[i],h+1):
            t = comb(C[i]+1,j-V[i])
            for k,a in enumerate(w):
                z[k+j] += t*a
        w = z
    return tuple(w)

@cache
def partial(a,b,ca,cb):
    p,q = weight(a,ca),weight(b,cb)
    if not p or not q:
        return ()
    w = [0]*(len(p)+len(q)-1)
    for i,t in enumerate(p):
        for j,s in enumerate(q):
            w[i+j] += t*s
    return tuple((j,k) for j,k in enumerate(w) if k)

@cache
def normalize(q,A,B):
    if A and (len(A)<q or not B):
        if len(A)==q and not B:
            q -= 1
        B = tuple(sorted(A+B))
        A = ()
    if not A and (q==0 or len(B)<=q):
        off = sum(C[i]+1 for i in B if V[i]==0)
        return (0,(),tuple(i for i in B if V[i])),off
    return (q,A,B),0

@cache
def rk(S):
    q,A,B = S
    return sum(C[i] for i in A+B)+(q if q else len(B))

@lru_cache(maxsize=384)
def rows(S):
    q,A,B = S
    cnt = Counter()
    for a,da,ma in selections(A):
        for b,db,mb in selections(B):
            if not (da or db):
                continue
            l = len(a)+len(b)
            if q:
                s = min(q,l)-int(bool(A) and a==A and not b)
                ca = int(min(q,l+1)-int(bool(A) and len(a)==q-1 and not b)==s)
                cb = int(min(q,l+1)==s)
            else:
                ca = cb = 0
            T,off = normalize(q,a,b)
            for t,h in partial(da,db,ca,cb):
                cnt[T,t+off] += ma*mb*h
    return tuple((T,k,rk(S)-rk(T)-k,h) for (T,k),h in cnt.items())

@cache
def terms(S,j):
    W = [0]*(rk(S)+1)
    for T,k,d,h in rows(S):
        assert d>0
        W[d] += h*fh(T,k+j)[0]
    t = u = 0
    for d,w in enumerate(W):
        w = -w if d&1 else w
        t += w
        u += w << (K*d)
    return t,u

@cache
def fh(S,k):
    if rk(S)+k==0:
        return 1,1
    t = u = 0
    for j in range(k+1):
        a,b = terms(S,j)
        if j<k:
            f = fh(S,j)[0]
            a += f
            b += f
        m = comb(k,j)*(-1 if (k-j)&1 else 1)
        t += m*a
        u += (m*b) << (K*(k-j))
    h,rem = divmod(t-u,Q-1)
    assert not rem
    return h-u,h

@cache
def component(q,A,B):
    S,k = normalize(q,A,B)
    r = rk(S)+k
    h = fh(S,k)[1]
    H = []
    for _ in range(r):
        z = h % Q
        if z>Q//2:
            z -= Q
        H.append(z)
        h = (h-z)//Q
    assert h==0 and H==H[::-1]
    g = []
    for j in range((r-1)//2+1):
        g.append(H[j]-sum(w*comb(r-1-2*i,j-i) for i,w in enumerate(g)))
    return tuple(g)

cutStrings = {
    12:"1/128 1/16 1/4 1",
    13:"1/128 1/32 1/8 1/2 2",
    14:"1/256 1/32 1/8 1/4 1",
    15:"1/512 1/64 1/16 1/4 1 2",
    16:"1/512 1/64 1/16 1/8 1/2 1",
    17:"1/1024 1/128 1/32 1/8 1/4 1 2",
    18:"1/2048 1/128 1/32 1/16 1/4 1/2 2",
    19:"1/2048 1/256 1/64 1/16 1/8 1/2 1 3",
    20:"1/4096 1/256 1/64 1/16 1/8 1/4 1 2",
    21:"1/8192 1/512 1/64 1/32 1/8 1/4 1/2 1 3"
}

@cache
def forms(r):
    d = (r-1)//2
    cuts = list(map(Fraction,cutStrings[r].split()))
    assert len(cuts)==d-1 and sorted(cuts)==cuts
    return [[(-1)**(j+1)*(-f.numerator)**i*f.denominator**(d-i) for i in range(d+1)]
            for j,f in enumerate(cuts)]

def cert(g,r):
    return (g[0],*(sum(a*b for a,b in zip(w,g)) for w in forms(r)),g[-1])

legs = ((0,1),(2,3),(4,5),(6,7))
VC = tuple(legs[i]+legs[j] for i in range(4) for j in range(i) if (i,j)!=(3,2))
PC = ((0,1,2),(3,4,5),(0,4,6),(3,1,6),(0,5,7),(3,2,7),(1,5,8),(4,2,8))
VG = [tuple(2*j+(v^f[i]) for i,j in enumerate(ab+cd) for v in range(2))
      for ab in permutations((0,1)) for cd in permutations((2,3))
      for f in product(range(2),repeat=4)]
PCset = {frozenset(s) for s in PC}
PG = [p+b for p in permutations(range(6)) for b in permutations(range(6,9))
      if {frozenset((p+b)[i] for i in s) for s in PC}==PCset]
assert (len(VG),len(PG))==(64,12)

for q,N,caps,group in ((4,8,VC,VG),(3,9,PC,PG)):
    # A flag can be affected by a circuit-hyperplane only at full-page
    # mask C or C-{i}. Nested masks cannot hit two distinct such caps.
    assert all(len(set(a)&set(b))<=q-2 for a in caps for b in caps if a!=b)
    h = len(caps)
    bag = [10**i for i in range(5)]
    table = {}
    for A in combinations_with_replacement(range(5),q):
        a = sum(bag[i] for i in A)
        for B in combinations_with_replacement(range(5),N-q):
            total = a+sum(bag[i] for i in B)
            U = component(q,(),tuple(sorted(A+B)))
            Z = component(q,A,B)
            E = tuple(h*z-(h-1)*u for u,z in zip(U,Z))
            r = q+sum(C[i] for i in A+B)
            table[total,a] = cert(E,r)

    seen = bytearray(5**N)
    pow5 = tuple(5**i for i in range(N))
    perms = [tuple(pow5[i] for i in p) for p in group]
    mins = {}
    orbit_counts = Counter()
    labeled_counts = Counter()
    failures = Counter()
    nonstrict = Counter()
    first = {}
    baseline_fail = 0
    base_orbits = 0
    for code in range(len(seen)):
        if seen[code]:
            continue
        z = code
        col = []
        for i in range(N):
            z,a = divmod(z,5)
            col.append(a)
        orbit = {sum(a*w for a,w in zip(col,p)) for p in perms}
        for z in orbit:
            seen[z] = 1
        r = 12+sum(i>=2 for i in col)
        b = [bag[i] for i in col]
        total = sum(b)
        vectors = [table[total,sum(b[i] for i in cap)] for cap in caps]
        scores = tuple(map(sum,zip(*vectors)))
        assert all(w%h==0 for w in scores)
        scores = tuple(w//h for w in scores)
        if r not in mins:
            mins[r] = scores
        else:
            mins[r] = tuple(map(min,mins[r],scores))
        orbit_counts[r] += 1
        labeled_counts[r] += len(orbit)
        baseline = all(V[i]==0 for i in col)
        base_orbits += baseline
        baseline_fail += int(baseline and min(scores)<=0)
        if min(scores)<=0:
            nonstrict[r] += 1
        if min(scores)<0:
            failures[r] += 1
            if r not in first:
                first[r] = (tuple(col),scores)
    assert sum(labeled_counts.values())==5**N
    print(("Vamos" if q==4 else "non-Pappus"),"Newton orbit counts by rank",
          sorted(orbit_counts.items()),"total",sum(orbit_counts.values()),
          "labeled",sum(labeled_counts.values()),"baseline orbits",base_orbits,
          "baseline non-strict",baseline_fail,"non-strict including zeros",dict(nonstrict),
          "negative",dict(failures),flush=True)
    for r in sorted(mins):
        print("r",r,"min g0",mins[r][0],"min signed cleared interior",min(mins[r][1:-1]),
              "min leading",mins[r][-1],"failing cut indices",
              [j for j,z in enumerate(mins[r]) if z<0],flush=True)
    print("first exceptions if any",first,"elapsed",round(time.monotonic()-start,2),flush=True)
```
