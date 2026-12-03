```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

import numpy as np
import sympy as sp
from collections import Counter
from fractions import Fraction as F
from itertools import combinations
from pysat.solvers import Solver

# A larger edge master: fix KG(8,2) and optimize ALL 28*f incidences
# of f independent new types simultaneously. The fixed core has chi=6.
edges = list(combinations(range(8),2))
h = len(edges)
full = (1<<h)-1
C0 = np.array([[int(set(e).isdisjoint(d)) for d in edges] for e in edges],
              dtype=np.int64)
star = [sum(1<<j for j,e in enumerate(edges) if i in e) for i in range(8)]
anchor = [edges.index((i,i+1)) for i in range(0,8,2)]

def matching(S):
    return len(set(x for j in S for x in edges[j])) == 2*len(S)

M3 = [s for s in combinations(range(h),3) if matching(s)]
M4 = [s for s in combinations(range(h),4) if matching(s)]
assert len(M4)==105
def colorings(k):
    def forbid(S,red):
        return [(-1 if red else 1)*(i+1) for i in S]
    red = [(i,j) for i,j in combinations(range(h),2) if C0[i,j]] if k==1 else M3
    blue = M4 if k==1 else M3
    res = []
    with Solver(name="g3",bootstrap_with=([forbid(s,True) for s in red]+
                                          [forbid(s,False) for s in blue])) as sat:
        while sat.solve():
            m = sat.get_model()[:h]
            res.append(sum(1<<i for i in range(h) if m[i]>0))
            sat.add_clause([-x for x in m])
    return sorted(res)
assert colorings(1)==sorted(star) and not colorings(2)

# A maximal matching-number-three family on eight points has a Tutte
# barrier S, with |S|+2 odd complete components outside S. SAT also
# checks independently that the resulting list covers EVERY legal row.
def odd_parts(points,k):
    if k==0:
        if not points:
            yield ()
        return
    if len(points)<k:
        return
    a,*rest = points
    for z in range(0,len(points)-k+1,2):
        for P in combinations(rest,z):
            tail = [x for x in rest if x not in P]
            for Q in odd_parts(tail,k-1):
                yield ((a,)+P,)+Q

rows = set()
for k in range(4):
    for S in combinations(range(8),k):
        for parts in odd_parts([x for x in range(8) if x not in S],k+2):
            rows.add(sum(1<<i for i,(a,b) in enumerate(edges)
                         if a in S or b in S or any(a in P and b in P for P in parts)))
rows = sorted(rows)
pm = [sum(1<<i for i in s) for s in M4]
for r in rows:
    assert not any(r&m==m for m in pm)
    assert all(any((r|1<<j)&m==m for m in pm) for j in range(h) if not r>>j&1)
with Solver(name="g3",bootstrap_with=[[-i-1 for i in s] for s in M4]) as sat:
    for r in rows:
        sat.add_clause([j+1 for j in range(h) if not r>>j&1])
    assert not sat.solve()

Arows = ((np.array(rows)[:,None]>>np.arange(h))&1).astype(np.int64)
block = np.zeros(len(rows),dtype=int)
for j,s in enumerate(star):
    ms = [sum(1<<i for i in m) for m in M3 if all(not s>>i&1 for i in m)]
    for i,r in enumerate(rows):
        if r&s and any(r&m==m for m in ms):
            block[i] |= 1<<j
usable = [np.flatnonzero((block&s)==s) for s in range(256)]
assert len(usable[-1])>0
print("core order",h,"core 1+3 / 2+2 colorings",8,0,
      "complete SAT-verified list of maximal legal rows",len(rows),
      "number blocking all colorings alone",len(usable[-1]),flush=True)

subs = [[z for z in range(s+1) if z&s==z] for s in range(256)]
def master(coeff,old,stats):
    # For nonnegative coefficients no feasible optimum is lost by using
    # maximal rows, since blocking is increasing. Keep an incumbent on ties.
    assert coeff.min()>=0
    f = len(coeff)
    vals = coeff@Arows.T
    active = 0
    oldscore = None if old is None else sum(int(vals[i,r]) for i,r in enumerate(old))
    memo = {}
    stats["global edge solves"] += 1
    while True:
        S = subs[active]
        for s in S:
            if s not in memo:
                idx = usable[s]
                win = idx[np.argmax(vals[:,idx],axis=1)]
                memo[s] = win,vals[np.arange(f),win]
        # Assign responsibility for each separated coloring to a free row.
        # Rows may block additional colorings at no cost.
        dp = {0:0}
        back = []
        for i in range(f):
            nxt,par = {},{}
            for s in S:
                z = max((v for v in subs[s] if (s^v) in dp),
                        key=lambda v:dp[s^v]+int(memo[v][1][i]))
                nxt[s] = dp[s^z]+int(memo[z][1][i])
                par[s] = z
            back.append(par)
            dp = nxt
        if oldscore is not None and dp[active]==oldscore:
            return old
        s = active
        opt = [0]*f
        for i in reversed(range(f)):
            z = back[i][s]
            opt[i] = int(memo[z][0][i])
            s ^= z
        covered = int(np.bitwise_or.reduce(block[opt]))
        if covered==255:
            assert oldscore is None or dp[active]>oldscore
            return opt
        bad = 255^covered
        assert not bad&active
        active |= bad&-bad
        stats["separated coloring cuts"] += 1

def matrix(rr):
    A = np.zeros((h+len(rr),h+len(rr)),dtype=np.int64)
    A[:h,:h] = C0
    A[h:,:h] = Arows[rr]
    A[:h,h:] = Arows[rr].T
    return A

rng = np.random.default_rng(815196)
target = F(9,16)
den = 8192
def exact(A,b):
    n = int(b@b)
    P = sp.Matrix((A*(b*b)).tolist()).charpoly().as_poly()
    roots = P.intervals(eps=sp.Rational(1,10**13))
    assert sum(m for _,m in roots)==len(A)
    out = []
    for (a,z),m in roots:
        if z>0:
            assert a>=0
            out.append((int(sp.floor(a*10**9)),int(sp.ceiling(z*10**9)),m))
    lo = F(sum(m*a*a for a,_,m in out),10**18*n*n)
    hi = F(sum(m*z*z for _,z,m in out),10**18*n*n)
    return lo,hi,out

def witness(rr,b,book):
    A = matrix(rr)
    n = int(b@b)
    assert int(np.bitwise_or.reduce(block[rr]))==255
    B = A*b[:,None]*b
    e,V = np.linalg.eigh(B/n)
    def gram(e):
        H = np.rint(den*V*np.sqrt(np.maximum(e,0))).astype(np.int64)
        return H@H.T
    G = gram(e)
    key = tuple(rr),tuple(b.tolist())
    if key not in book["seen"]:
        book["seen"].add(key)
        inner = int((G*B).sum())
        sq = lambda X:sum(int(v)**2 for v in X.flat)
        lo = F(max(inner,0)**2,n*n*sq(G))
        hi = F(sq(den**2*B+n*gram(-e)),n*n*den**4)
        assert lo<=hi
        if hi>=target:
            l,u,pos = exact(A,b)
            lo,hi = max(lo,l),min(hi,u)
            print("threshold isolation",list(map(hex,(rows[r] for r in rr))),
                  (b*b).tolist(),pos,lo,hi,flush=True)
        if lo>book["lo"]:
            book.update(lo=lo,best=(rr.copy(),b.copy()))
        book["hi"] = max(book["hi"],hi)
    return A,G

def weights(A,b,G,cap):
    T = A*G
    for i in rng.permutation(len(b)):
        old = int(b[i])
        num,bot = int(b@T@b),int(b@b)
        slope = 2*int(T[i]@b)
        top,denom,win = num,bot,old
        for z in range(1,cap+1):
            v,d = num+(z-old)*slope,bot+z*z-old*old
            if v*denom>top*d:
                top,denom,win = v,d,z
        b[i] = win

def ceil(z):
    return -((-z.numerator)//z.denominator)

for cap in (1,4,12,24):
    book = dict(seen=set(),lo=F(0),hi=F(0))
    stats = Counter()
    for f in (1,3,8,14):
        t = h+f
        for trial in range(10):
            # A PSD start with positive cross coefficients; no restriction
            # to neighborhoods coming from the standard KG(9,2) extension.
            Y = rng.integers(0,20,(t,7),dtype=np.int64)
            rr = master((Y@Y.T)[h:,:h],None,stats)
            b = rng.integers(1,cap+1,t,dtype=np.int64)
            if trial%4==0:
                b[:] = 1
            if trial%4==1:
                b[:] = 1
                b[anchor] = cap
            for _ in range(10):
                prev = tuple(rr),tuple(b.tolist())
                A,G = witness(rr,b,book)
                # If needed add alpha*J to the PSD witness, not to the
                # adjacency or the measured energy. Positive normalization
                # to Frobenius norm one does not change its edge optimizer.
                shift = max(0,-int(G[h:,:h].min()))
                stats["spectral steps requiring PSD shift"] += shift>0
                C = (G[h:,:h]+shift)*b[h:,None]*b[:h]
                rr = master(C,rr,stats)
                A,G = witness(rr,b,book)
                weights(A,b,G,cap)
                if prev==(tuple(rr),tuple(b.tolist())):
                    break
            witness(rr,b,book)
    rr,b = book["best"]
    n = int(b@b)
    lo,hi,pos = exact(matrix(rr),b)
    print("cap",cap,"states",len(book["seen"]),dict(stats),
          "max s+/n² endpoints / 1e9",int(book["lo"]*10**9),ceil(book["hi"]*10**9),
          "best row masks (bit j = lex pair j of 0..7)",[hex(rows[r]) for r in rr],
          "bag sizes (core then free)",(b*b).tolist(),"n",n,
          "positive intervals / 1e9 and multiplicities",pos,
          "D endpoints / 1e6",int((target-hi)*n*n*10**6//1),
          ceil((target-lo)*n*n*10**6),flush=True)
```
