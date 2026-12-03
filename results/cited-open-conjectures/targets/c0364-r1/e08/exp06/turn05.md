```python
from collections import Counter, defaultdict
from functools import cache
from itertools import accumulate
from fractions import Fraction
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool

# Extend the unbounded width-deficit screen to t=0 and t=2.
# W=sum(b), a=(b_1,1+b_2,...,1+b_9), mu=(W-t,tail).
start = monotonic()

def parts(n, cap, h):
    if n == 0:
        yield ()
    elif h:
        for x in range(min(n,cap),0,-1):
            for rest in parts(n-x,x,h-1):
                yield (x,)+rest

def splits(t,h):
    if h==1:
        yield (t,)
    else:
        for x in range(t+1):
            for rest in splits(t-x,h-1):
                yield (x,)+rest

def templates(t,tail):
    # For rows 2,...,9 the numbers of non-1s are 1+z_i, sum z_i=t.
    # Enumerate their words by outer-corner growth, enforcing the breaks
    # between rows before inserting any 1s.
    result = []
    h = len(tail)
    for z in splits(t,8):
        cuts = tuple(accumulate((0,)+tuple(1+x for x in z)))
        cutset = set(cuts)
        used, w = [0]*h, []
        def grow():
            k = len(w)
            if k!=cuts[-1]:
                limit = h if k in cutset else w[-1]-1
                for j in range(limit):
                    if used[j]>=tail[j] or (j and used[j]>=used[j-1]):
                        continue
                    w.append(j+2)
                    used[j]+=1
                    grow()
                    used[j]-=1
                    w.pop()
                return
            rows = ((),)+tuple(tuple(w[u:v]) for u,v in zip(cuts,cuts[1:]))
            req = []
            twos = lost = 0
            for i in range(1,9):
                # If the upper row ends in a non-1 that is too large,
                # it must acquire at least one 1 to fix the overlap.
                local = z[i-1]+int(i<8 and rows[i][-1]>=rows[i+1][0])
                if local:
                    req.append((i,local))
                twos += rows[i].count(2)
                if twos+lost:
                    req.append((9+i-1,twos+lost))
                lost += z[i-1]
            result.append((tuple(req),rows))
        grow()
    return result

interior = [(i,j) for i in range(1,9) for j in range(1,i)]
rh = []
for i in range(2,10):
    for j in range(1,i):
        rh.extend([((i,j),(i-1,j-1),(i,j-1),(i-1,j)),
                   ((i-1,j),(i,j),(i-1,j-1),(i,j+1))])
for i in range(1,9):
    for j in range(1,i+1):
        rh.append(((i,j-1),(i,j),(i-1,j-1),(i+1,j)))
idx = np.array([[10*i+j for i,j in r] for r in rh]).T
A = np.array([[sum((1 if k<2 else -1) for k,v in enumerate(r) if v==u)
               for u in interior] for r in rh],dtype=np.int64)
bits = [sum((int(v)%2)<<j for j,v in enumerate(row)) for row in A]

@cache
def dim_bound(mask):
    ids = np.flatnonzero(np.frombuffer(mask,dtype=np.bool_))
    B = A[ids]
    lp = linprog(np.ones(len(ids)),A_eq=B.T,b_eq=np.zeros(28),
                 bounds=(1,None),method="highs")
    if not lp.success:
        return None
    good = False
    for m in (1,2,6,60,2520,360360):
        if max(lp.x)*m > 10**12:
            break
        v = np.rint(lp.x*m).astype(np.int64)
        if min(v)>0 and not np.any(v@B):
            good = True
            break
    if not good:
        f = [Fraction(float(x)).limit_denominator(100000) for x in lp.x]
        m = lcm(*(x.denominator for x in f))
        v = [int(x*m) for x in f]
        if min(v)<=0 or any(sum(x*int(y) for x,y in zip(v,col)) for col in B.T):
            return None
    basis = {}
    for i in ids:
        v = bits[i]
        while v:
            j = v.bit_length()
            if j not in basis:
                basis[j] = v
                break
            v ^= basis[j]
    return 28-len(basis)

def hull(b,t,tail,three):
    a = (b[0],)+tuple(x+1 for x in b[1:])
    lam = tuple(sum(b[i+1:]) for i in range(9))
    nu = tuple(x+y for x,y in zip(lam,a))
    mu = (sum(b)-t,)+tail
    S,words = [],[]
    for rows in three:
        cnt = np.zeros((10,10),dtype=np.int64)
        word = []
        for i,row in enumerate(rows):
            assert len(row)<=a[i]
            row = row+(1,)*(a[i]-len(row))
            word.append(''.join(map(str,row)))
            for x in row:
                cnt[i+1,x]+=1
        assert tuple(cnt.sum(axis=0)[1:len(mu)+1])==mu
        H = cnt.cumsum(0).cumsum(1)+np.cumsum((0,)+lam)[:,None]
        p,q,r,s = H.ravel()[idx]
        S.append(p+q-r-s)
        words.append('/'.join(word))
    S = np.array(S)
    assert S.min()>=0 and len(set(words))==3
    d = dim_bound((S.sum(axis=0)==0).tobytes())
    if d==2 and all(np.any((S[j]>0)&(S[(j+1)%3]==0)&(S[(j+2)%3]==0))
                    for j in range(3)):
        typ = 2
    elif d==1 and sum(np.any((S[j]==0)&(S[(j+1)%3]>0)&(S[(j+2)%3]>0))
                      for j in range(3))==2:
        typ = 1
    else:
        typ = None
    return typ,(a,lam,mu,nu,words,d)

def doubled(a,mu):
    # Independent ordinary LR count; the adjacent overlap is two cells.
    h = len(mu)
    target = tuple(2*x for x in mu)
    @cache
    def visit(i,p,top):
        if i==9:
            return int(p==target)
        if any(p[j]<target[j+9-i] for j in range(h-(9-i))):
            return 0
        L = 2*a[i]
        used,row = list(p),[]
        def fill(k,ceiling):
            if k==L:
                return visit(i+1,tuple(used),tuple(row[-2:]))
            lo = top[k]+1 if i and k<2 else 1
            n = 0
            for v in range(lo,min(i+1,ceiling)+1):
                j = v-1
                if used[j]>=target[j] or (j and used[j]>=used[j-1]):
                    continue
                used[j]+=1
                row.append(v)
                n+=fill(k+1,v)
                row.pop()
                used[j]-=1
            return n
        return fill(0,h)
    ans = visit(0,(0,)*h,())
    visit.cache_clear()
    return ans

def frontier(t,tail,shown):
    K = tail[0]+t
    # Each z_i is <=t. Capping b_i at K leaves >=M ones in a
    # capped row at stretch M, and >=M*tail[0] ones in later prefixes.
    allw = templates(t,tail)
    grouped = defaultdict(list)
    for j,(req,rows) in enumerate(allw):
        grouped[req].append(j)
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
                v = prev[max(0,j-z)]
                prem = [-B[i][z],B[i][z+1]]
                C.extend([prem+[-v,U[i][j]],prem+[v,-U[i][j]]])
    C.append([U[-1][K]])
    V = B+U
    flags = []
    deny = [[0]*(K+1) for _ in range(18)]
    for req,ids in grouped.items():
        terms = [V[i][z] for i,z in req]
        mask = sum(1<<j for j in ids)
        for i,z in req:
            deny[i][z-1] |= mask
        if len(ids)>3:
            C.append([-v for v in terms])
        else:
            for _ in ids:
                u = P.id()
                C.append([u]+[-v for v in terms])
                C.extend([[-u,v] for v in terms])
                flags.append(u)
    hist = Counter()
    if len(flags)<3:
        return hist,True
    C.extend(CardEnc.equals(flags,bound=3,vpool=P,encoding=EncType.seqcounter).clauses)
    for line in deny:
        for j in reversed(range(K)):
            line[j] |= line[j+1]
    full = (1<<len(allw))-1
    def possible(b):
        s = full
        for i,(v,p) in enumerate(zip(b,accumulate(b))):
            s &= ~deny[i][v] & ~deny[9+i][min(K,p)]
        return s
    with Solver(name='g4',bootstrap_with=C) as sol:
        while sol.solve():
            model = set(sol.get_model())
            b = [sum(v in model for v in line[1:K+1]) for line in B]
            assert possible(b).bit_count()==3
            for i in range(9):
                lo,hi = b[i],K
                while lo<hi:
                    mid = (lo+hi+1)//2
                    b[i] = mid
                    if possible(b).bit_count()==3:
                        lo = mid
                    else:
                        hi = mid-1
                b[i] = lo
            s = possible(b)
            three = []
            while s:
                bit = s&-s
                three.append(allw[bit.bit_length()-1][1])
                s -= bit
            assert len(three)==3
            typ,cert = hull(b,t,tail,three)
            if typ not in shown or typ is None:
                a,lam,mu,nu,words,d = cert
                f2 = doubled(a,mu)
                print("deficit",t,"hull",typ,"dimension bound",d,
                      "a,lambda,mu,nu =",a,lam,mu,nu,
                      "base reverse-row words",words,"F(2)",f2,flush=True)
                if typ is not None:
                    assert f2==4+typ
                shown.add(typ)
            hist[typ]+=1
            if typ is None or monotonic()-start>252:
                return hist,False
            sol.add_clause([B[i][v+1] for i,v in enumerate(b) if v<K])
    return hist,True

for t in (0,2):
    shown,total = set(),Counter()
    for tail in sorted(parts(8+t,8+t,8),key=lambda p:(p[0],p)):
        hist,done = frontier(t,tail,shown)
        total.update(hist)
        print("deficit",t,"tail",tail,"maximal hulls",dict(hist),
              "complete",done,"elapsed",round(monotonic()-start,1),flush=True)
        if not done:
            break
    print("deficit",t,"total",dict(total),"complete",done,flush=True)
    if not done:
        break
```
