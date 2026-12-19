```python
import itertools as it
import math
import time
from collections import Counter
from threading import Timer
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

sites = [(0,0,0),(1,0,0),(0,1,0),(1,1,0),(2,0,0),(0,2,0),
         (0,0,1),(1,0,1),(0,1,1),(1,1,1)]

# At each site, retain four certified features of R[2r]:
# contains zero, has >=2 elements, has >=3 elements, is full.
# A projected witness is tag-independent if every factor contains zero,
# one factor is full, or two different factors have sizes >=3 and >=2.
def local(m):
    R = [0]*(sum(m)+1)
    for parity in it.product(range(2),repeat=4):
        if any(p>n for p,n in zip(parity,m)):
            continue
        x = 0
        for t,p in enumerate(parity):
            if p: x ^= t
        hi = sum(n-((n-p)%2) for n,p in zip(m,parity))
        for h in range(sum(parity),hi+1,2):
            R[h] |= 1<<x
    return R

def feature(R):
    f = 0
    for r in range(1,5):
        a = R[2*r] if 2*r < len(R) else 0
        n = a.bit_count()
        for j,test in enumerate((a&1,n>=2,n>=3,n==4)):
            if test: f |= 1<<(4*(r-1)+j)
    return f

dom = [{} for _ in range(10)]
for m in it.product(range(8),repeat=4):
    R = local(m)
    if len(R)>8 and R[8]&1:
        continue
    c = sum(m)
    assert c<=9
    dom[c].setdefault(feature(R),m)

def minimal(A):
    out = []
    for a in sorted(set(A),key=lambda x:(x.bit_count(),x)):
        if not any((a&b)==b for b in out):
            out.append(a)
    return out

def bits(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

# Minimal positive feature clauses forced at capacity >=c.
# Valid also at larger capacities by deleting down to c at this site.
primes = []
for c,ds in enumerate(dom):
    H = [0]
    for f in minimal(ds):
        H = minimal(q for p in H
                    for q in ([p] if p&f else [p|(1<<i) for i in bits(f)]))
    primes.append(H)
print("capacity / distinct even-feature profiles / minimal profiles / prime constraints:",
      [(c,len(ds),len(minimal(ds)),len(primes[c])) for c,ds in enumerate(dom)],flush=True)

# Work with pairs of terms at each site, without assuming their tags agree.
# The resulting projected coordinates are reduced modulo 4 rather than 8.
def half(points):
    out = {}
    for w in it.product(range(5),repeat=len(points)):
        h = sum(w)
        if h>12 or h%4: continue
        x,y = (sum(a*s[j] for a,s in zip(w,points))%4 for j in (0,1))
        out.setdefault((h,x,y),[]).append(w)
    return out

lo,hi = half(sites[:6]),half(sites[6:])
W = []
for L in (4,12):
    start = len(W)
    for (h,x,y),rows in hi.items():
        W.extend(a+b for a in lo.get((L-h,(-x)%4,(-y)%4),[]) for b in rows)
    print("even projected rows at original length",2*L,":",len(W)-start,flush=True)

pool = IDPool()
C = [[None]+[pool.id(("cap",i,h)) for h in range(1,10)] for i in range(10)]
F = [[pool.id(("feature",i,b)) for b in range(16)] for i in range(10)]
s = Solver(name='cadical195')
for i in range(10):
    for h in range(2,10):
        s.add_clause([-C[i][h],C[i][h-1]])
    for c in range(1,10):
        for clause in primes[c]:
            s.add_clause([-C[i][c]]+[F[i][b] for b in bits(clause)])
    for r in range(4):
        for j in (2,3):
            s.add_clause([-F[i][4*r+j], F[i][4*r+j-1]])
        s.add_clause([-F[i][4*r+3],F[i][4*r]])
s.add_clause([C[4][1]])
s.add_clause([C[5][1]])
flat = [v for row in C for v in row[1:]]
s.append_formula(CardEnc.equals(flat,bound=47,vpool=pool,encoding=EncType.totalizer).clauses)

rules = Counter()
for wi,w in enumerate(W):
    used = [(i,r) for i,r in enumerate(w) if r]
    s.add_clause([-F[i][4*(r-1)] for i,r in used])
    rules["all-zero"] += 1
    fit = pool.id(("fit",wi))
    s.add_clause([fit]+[-C[i][2*r] for i,r in used])
    for i,r in used:
        s.add_clause([-fit,-F[i][4*(r-1)+3]])
        rules["full"] += 1
        for j,t in used:
            if i==j: continue
            s.add_clause([-fit,-F[i][4*(r-1)+2],-F[j][4*(t-1)+1]])
            rules["3+2"] += 1

print("rules",dict(rules),"solver vars/clauses",s.nof_vars(),s.nof_clauses(),flush=True)
# Bound conflicts deterministically instead of allowing an inconclusive
# search to consume the run. Solve by lower-plane population if needed.
def solve(assumptions,budget):
    s.conf_budget(budget)
    return s.solve_limited(assumptions=assumptions)

start = time.monotonic()
ans = solve([],150000)
print("root robust-rule feasibility:",ans,"seconds",round(time.monotonic()-start,1),
      "conflicts",s.accum_stats()["conflicts"],flush=True)

if ans is None:
    excluded = []
    for a,b in it.product(range(1,10),repeat=2):
        if a>b: continue  # swapping the first two projected coordinates
        if time.monotonic()-start>175: break
        aa = [C[4][a],C[5][b]]
        if a<9: aa.append(-C[4][a+1])
        if b<9: aa.append(-C[5][b+1])
        tmp = solve(aa,15000)
        if tmp is False: excluded.append((a,b))
        if tmp is True:
            ans = True
            break
    print("exactly excluded extra-population pairs, up to swap:",excluded,flush=True)

if ans is True:
    M = set(s.get_model())
    caps = [sum(v in M for v in row[1:]) for row in C]
    ms = []
    for c,row in zip(caps,F):
        flags = sum(1<<b for b,v in enumerate(row) if v in M)
        ms.append(next(m for f,m in dom[c].items() if f&flags==f))
    assert sum(caps)==47 and caps[4]*caps[5]
    R = [local(m) for m in ms]
    possible = Counter()
    for w in W:
        if any(2*r>c for r,c in zip(w,caps)): continue
        parts = [row[2*r] for row,r in zip(R,w)]
        sizes = sorted([u.bit_count() for u in parts],reverse=True)
        assert not all(u&1 for u in parts) and sizes[0]<4 and not (sizes[0]>=3 and sizes[1]>=2)
        reach = {0}
        for u in parts:
            reach = {a^b for a in reach for b in bits(u)}
        if 0 in reach: possible[2*sum(w)] += 1
    dp = np.zeros((25,8,8,8,4),dtype=np.int64)
    dp[0,0,0,0,0] = 1
    for xyz,m in zip(sites,ms):
        for t,n in enumerate(m):
            for _ in range(n):
                dp[1:] += np.roll(dp[:-1],xyz,axis=(1,2,3))[...,np.arange(4)^t]
    assert int(dp[24].sum())==math.comb(47,24)
    print("robust-rule survivor capacities",caps,"multiplicities in site order",ms)
    print("actual even projected rows with a tag-zero realization",dict(possible))
    print("independent full indexed N8,N24",int(dp[8,0,0,0,0]),int(dp[24,0,0,0,0]))
elif ans is False:
    print("EXHAUSTED: every admissible profile has a robust even-site 8- or 24-sum.")
```

