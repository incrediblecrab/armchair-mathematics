```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from math import lcm
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Unbounded nine-row slice: mu_1 = ribbon width - 1.
# b_i counts column tops in row i: b_1=a_1, b_i=a_i-1 thereafter.
# The unique column whose top is not 1 is in some row p>1.
R, t = 9, 1
start = monotonic()

def partitions(n, cap, length):
    if not n:
        yield ()
    elif length:
        for j in range(min(n,cap),0,-1):
            for rest in partitions(n-j,j,length-1):
                yield (j,)+rest

def candidates(tail):
    # Outer-corner growth for the subsequence of letters >=2.
    # Split into eight reverse-read rows; insert the forced 1s afterward.
    h = len(tail)
    x = [0]*h
    w = []
    out = []
    def walk():
        if len(w)<9:
            for j in range(h):
                if x[j]==tail[j] or (j and x[j]==x[j-1]):
                    continue
                x[j]+=1
                w.append(j+2)
                walk()
                w.pop()
                x[j]-=1
            return
        for p in range(1,9):
            if w[p-1]<w[p]:
                continue
            rows = [()]
            pos = 0
            for i in range(1,9):
                size = 1+(i==p)
                rows.append(tuple(w[pos:pos+size]))
                pos += size
            # A support is a conjunction of lower bounds on b_i and
            # prefix B_i. These are row capacity, strict columns and ballot.
            req = []
            twos = 0
            for i in range(1,9):
                z = int(i==p)
                need = z + int(i<8 and rows[i][-1]>=rows[i+1][0])
                if need:
                    req.append((i,need))
                twos += rows[i].count(2)
                need = twos + int(p<i)
                if need:
                    req.append((9+i-1,need))
            out.append((tuple(req),tuple(rows)))
    walk()
    return out

# Integer certificate for the full fiber being the convex hull of its
# three base tableaux. Use the same triangular height coordinates at all M.
inside = [(i,j) for i in range(1,9) for j in range(1,i)]
rh = []
for i in range(2,10):
    for j in range(1,i):
        rh.extend([((i,j),(i-1,j-1),(i,j-1),(i-1,j)),
                   ((i-1,j),(i,j),(i-1,j-1),(i,j+1))])
for i in range(1,9):
    for j in range(1,i+1):
        rh.append(((i,j-1),(i,j),(i-1,j-1),(i+1,j)))
A = np.array([[sum((1 if k<2 else -1) for k,v in enumerate(r) if v==u)
               for u in inside] for r in rh],dtype=np.int64)
idx = np.array([[10*i+j for i,j in r] for r in rh]).T
bits = [sum((int(v)%2)<<j for j,v in enumerate(row)) for row in A]

@cache
def upper_dim(mask):
    ids = np.flatnonzero(np.frombuffer(mask,dtype=np.bool_))
    B = A[ids]
    lp = linprog(np.ones(len(ids)), A_eq=B.T, b_eq=np.zeros(28),
                 bounds=(1,None),method="highs")
    if not lp.success:
        return None
    good = False
    for m in (1,2,6,60,2520,360360):
        if m*max(lp.x)>10**12:
            break
        v = np.rint(m*lp.x).astype(np.int64)
        if min(v)>0 and not np.any(v@B):
            good = True
            break
    if not good:
        f = [Fraction(float(v)).limit_denominator(100000) for v in lp.x]
        m = lcm(*(v.denominator for v in f))
        v = [int(x*m) for x in f]
        if min(v)<=0 or any(sum(x*int(y) for x,y in zip(v,col)) for col in B.T):
            return None
    basis = {}
    for i in ids:
        s = bits[i]
        while s:
            j = s.bit_length()
            if j not in basis:
                basis[j] = s
                break
            s ^= basis[j]
    return 28-len(basis)

def hull(b,tail,three):
    a = (b[0],)+tuple(x+1 for x in b[1:])
    lam = tuple(sum(b[i+1:]) for i in range(9))
    nu = tuple(x+y for x,y in zip(lam,a))
    mu = (sum(b)-1,)+tail
    slacks, words = [], []
    for rows in three:
        cnt = np.zeros((10,10),dtype=np.int64)
        word = []
        for i,row in enumerate(rows):
            row = row+(1,)*(a[i]-len(row))
            assert len(row)==a[i]
            word.append(''.join(map(str,row)))
            for x in row:
                cnt[i+1,x]+=1
        assert tuple(cnt.sum(0)[1:1+len(mu)])==mu
        H = cnt.cumsum(0).cumsum(1) + np.cumsum((0,)+lam)[:,None]
        p,q,r,s = H.ravel()[idx]
        slacks.append(p+q-r-s)
        words.append('/'.join(word))
    S = np.array(slacks)
    assert S.min()>=0 and len(set(words))==3
    d = upper_dim((S.sum(axis=0)==0).tobytes())
    if d==2 and all(np.any((S[j]>0)&(S[(j+1)%3]==0)&(S[(j+2)%3]==0))
                    for j in range(3)):
        return 2,(a,lam,mu,nu,words)
    if d==1 and sum(np.any((S[j]==0)&(S[(j+1)%3]>0)&(S[(j+2)%3]>0))
                    for j in range(3))==2:
        return 1,(a,lam,mu,nu,words)
    return None,(a,lam,mu,nu,words,d)

def frontier(tail):
    K = tail[0]+1
    # b_i>K can be reduced to K at EVERY stretch. The row still has
    # >=M ones, and all subsequent prefixes have >=M*(K-1) ones,
    # enough for every 2. Non-1 row words are unchanged.
    allw = candidates(tail)
    grouped = defaultdict(list)
    for k,(req,rows) in enumerate(allw):
        grouped[req].append(k)
    P = IDPool()
    yes = P.id()
    C = [[yes]]
    B = [[yes]+[P.id() for _ in range(K)]+[-yes] for _ in range(9)]
    U = [[yes]+[P.id() for _ in range(K)] for _ in range(9)]
    C.append([B[0][1]])
    for i in range(9):
        for j in range(2,K+1):
            C.append([-B[i][j],B[i][j-1]])
        prev = U[i-1] if i else [yes]+[-yes]*K
        for z in range(K+1):
            for j in range(1,K+1):
                old = prev[max(0,j-z)]
                prem = [-B[i][z],B[i][z+1]]
                C.extend([prem+[-old,U[i][j]],prem+[old,-U[i][j]]])
    C.append([U[-1][K]])
    V = B+U
    flags = []
    for req,ids in grouped.items():
        terms = [V[i][z] for i,z in req]
        if len(ids)>3:
            C.append([-v for v in terms])
        else:
            for _ in ids:
                u = P.id()
                C.append([u]+[-v for v in terms])
                C.extend([[-u,v] for v in terms])
                flags.append(u)
    if len(flags)<3:
        return Counter(),True
    C.extend(CardEnc.equals(flags,bound=3,vpool=P,encoding=EncType.seqcounter).clauses)
    full = (1<<len(allw))-1
    deny = [[0]*(K+1) for _ in range(18)]
    for req,ids in grouped.items():
        m = sum(1<<j for j in ids)
        for i,z in req:
            deny[i][z-1] |= m
    for line in deny:
        for j in reversed(range(K)):
            line[j] |= line[j+1]
    def feasible(b):
        sums = accumulate(b)
        s = full
        for i,v in enumerate(b):
            s &= ~deny[i][v] & ~deny[9+i][min(K,next(sums))]
        return s

    hist = Counter()
    with Solver(name='g4',bootstrap_with=C) as sol:
        while sol.solve():
            model = set(sol.get_model())
            b = [sum(u in model for u in line[1:K+1]) for line in B]
            assert feasible(b).bit_count()==3
            # Maximize in the product order; counts are monotone in b.
            for i in range(9):
                lo,hi = b[i],K
                while lo<hi:
                    mid = (lo+hi+1)//2
                    b[i] = mid
                    if feasible(b).bit_count()==3:
                        lo = mid
                    else:
                        hi = mid-1
                b[i] = lo
            s = feasible(b)
            three = []
            while s:
                bit = s&-s
                three.append(allw[bit.bit_length()-1][1])
                s -= bit
            assert len(three)==3
            d,cert = hull(b,tail,three)
            if d not in shown or d is None:
                print("maximal boundary hull dimension",d,
                      "a,lambda,mu,nu,reverse-row words",cert,flush=True)
                shown.add(d)
            hist[d]+=1
            if d is None:
                return hist,False
            # Every smaller b with three tableaux embeds in this hull and
            # contains its three vertices under the same affine insertion
            # of ones. Its entire real fiber therefore equals that hull.
            sol.add_clause([B[i][v+1] for i,v in enumerate(b) if v<K])
            if monotonic()-start>255:
                return hist,False
    return hist,True

shown = set()
total = Counter()
tails = sorted(partitions(9,9,8),key=lambda p:(p[0],p))
for tail in tails:
    hist,done = frontier(tail)
    total.update(hist)
    print("tail",tail,"maximal segments/triangles",dict(hist),"complete",done,
          "elapsed",round(monotonic()-start,1),flush=True)
    if not done:
        break
print("total maximal boundaries",dict(total),"distinct tight sets",upper_dim.cache_info())
```
