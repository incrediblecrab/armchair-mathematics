```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
from functools import lru_cache
from math import lcm
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Complementary to the previous shells: limit the NUMBER of lengthened
# coordinates, but put NO limit on the number or magnitude of shortenings.
start = monotonic()
E = [(4*i+j,4*i+(j+1)%4) for i in range(3) for j in range(4)]
for i in range(2):
    E += [(4*i+j,4*i+4+j) for j in range(4)]
    E += [(4*i+(j+1)%4,4*i+4+j) for j in range(4)]
E.append((9,11))
base = np.array([1]*4+[11,11,3,3,11,1,11,3,3,2,1,5,9,1,11,7,1,1,11,1,1,1,1,9,1])
ell0 = 2-base%2
B = (base[4:28]-ell0[4:28])//2
U = (11-ell0[4:28])//2
grow = np.flatnonzero(B<U).tolist()

adj = [[] for _ in range(12)]
for i,(a,b) in enumerate(E):
    adj[a].append((b,i)); adj[b].append((a,i))
raw = {}
def walk(s,u,first,vis,cost,m):
    for v,i in adj[u]:
        d = cost+int(ell0[i])
        if d>11: continue
        n = m | ((1<<(i-4)) if 4<=i<28 else 0)
        if v==s and first<u and d%2:
            raw[n] = max(raw.get(n,0),(13-d)//2)
        elif v>s and not (vis>>v)&1:
            walk(s,v,v if first<0 else first,vis|1<<v,d,n)
for s in range(12): walk(s,s,-1,1<<s,0,0)
C = []
for m,r in sorted(raw.items(),key=lambda z:z[0].bit_count()):
    if not any(n&m==n and k>=r for n,k in C): C.append((m,r))
A = np.array([[(m>>j)&1 for j in range(24)] for m,_ in C],dtype=np.int16)
h = np.array([r for _,r in C],dtype=np.int16)
assert len(h)==887 and np.all(A@B>=h)
print("effective lengthening coordinates:",len(grow),"odd-cycle inequalities:",len(C),flush=True)

corners = [(0,0),(1,0),(0,1)]
M = np.arange(4096)
V = (M[None,:]>>np.arange(12)[:,None])&1
Z = np.array([V[a]*V[b] for a,b in E])
S = np.array([V[0]*V[2],V[1]*V[3]])
# At an extreme of the seam triangle, masks in zero-mass seam
# classes can be removed before running the core LP.
usable = []
for x,y in corners:
    masses = (1-x-y,x,y,x,y,5-x,5-y)
    usable.append(np.isin(M%16,[i for i,t in zip((0,1,2,4,8,5,10),masses) if t]))
bits = [[[0]*6 for i in range(24)] for p in corners]
wcount = [0]*3
stats = Counter()
failed = set()

def covered(x,k):
    n = (1<<wcount[k])-1
    for i,t in enumerate(x):
        n &= bits[k][i][t]
        if not n: return False
    return True

def certify(x,k):
    if covered(x,k): return True
    key = (bytes(x.astype(np.uint8)),k)
    if key in failed: return False
    L = ell0.copy()
    L[4:28] += 2*x
    ids = np.flatnonzero(usable[k] & ~Z[L==1].any(axis=0))
    p = corners[k]
    Q = np.vstack((np.ones(len(ids),int),V[:,ids],S[:,ids]))
    rhs = np.array([11]+[5]*12+[5-p[0],5-p[1]])
    ix = np.flatnonzero((L>1)&(L<10+L%2))
    H = Z[ix][:,ids]*(2*(L[ix]%2)-1)[:,None]
    b = L[ix]//2-5*(1-L[ix]%2)
    obj = ((2*(L%2)-1)[:,None]*Z[:,ids]*(L>1)[:,None]).sum(axis=0)
    r = linprog(obj,A_eq=Q,b_eq=rhs,A_ub=H,b_ub=b,method="highs-ds")
    stats["LP"]+=1
    if not r.success:
        assert r.status==2,r.message
        failed.add(key)
        return False  # only triggers subdivision, never proves infeasibility
    nz = np.flatnonzero(r.x>0)
    q = [Fraction(float(t)).limit_denominator(10**6) for t in r.x[nz]]
    D = lcm(*(t.denominator for t in q))
    w = np.array([int(t*D) for t in q],dtype=object)
    assert np.all(w>=0) and np.array_equal(Q[:,nz]@w,D*rhs)
    ov = Z[:,ids[nz]]@w
    ceil = lambda a:(int(a)+D-1)//D
    req = [2*ceil(z)+1 if t%2 else max(2,2*ceil(5*D-z)) for t,z in zip(L,ov)]
    assert np.all(req<=L)
    idx = 1<<wcount[k]
    wcount[k]+=1
    for i,t in enumerate(req[4:28]):
        for n in range((t-int(ell0[i+4]))//2,6): bits[k][i][n] |= idx
    assert covered(x,k)
    return True

unresolved = []
class OutOfTime(Exception): pass
def box(lo,hi,AA,hh):
    stats["nodes"]+=1
    if stats["nodes"]%256==0 and monotonic()-start>228: raise OutOfTime()
    slack = AA@hi-hh
    if len(slack) and slack.min()<0:
        stats["empty"]+=1
        return
    if len(slack):
        # Even with every other coordinate at its maximum, each edge on a
        # cycle may decrease from hi by at most that cycle's slack.
        bounds = np.min(np.where(AA,slack[:,None],99),axis=0)
        lo = np.maximum(lo,hi-bounds)
    short = hh-AA@lo
    if all(covered(lo,k) for k in range(3)):
        stats["cached boxes"]+=1
        return
    # If some odd cycle has length <=9 even the 11:5 bound is impossible
    # at this lower corner. No need to attempt to certify that corner.
    if not len(short) or short.max()<=1:
        if all(certify(lo,k) for k in range(3)):
            stats["LP boxes"]+=1
            return
    if not len(short) or short.max()<=0:
        L=ell0.copy(); L[4:28]+=2*lo
        unresolved.append((L.tolist(),[certify(lo,k) for k in range(3)]))
        return
    sel = short>0
    AA,hh,short = AA[sel],hh[sel],short[sel]
    width = hi-lo
    # Pick a variable from a violated cycle with few free coordinates.
    counts = AA@(width>0).astype(np.int16)
    row = int(np.argmin(counts))
    inds = np.flatnonzero((width>0)&(AA[row]>0))
    j = int(inds[np.argmax(AA[:,inds].sum(axis=0))])
    mid = int((lo[j]+hi[j])//2)
    lo2 = lo.copy(); lo2[j]=mid+1
    hi2 = hi.copy(); hi2[j]=mid
    box(lo,hi2,AA,hh)
    box(lo2,hi,AA,hh)

def run():
    for g in range(9):
        before = stats.copy()
        jobs=0
        try:
            for inc in combinations(grow,g):
                idx = list(inc)
                lo = np.zeros(24,dtype=np.int16)
                hi = B.astype(np.int16)
                lo[idx]=B[idx]+1
                hi[idx]=U[idx]
                box(lo,hi,A,h)
                jobs+=1
                if unresolved:
                    print("unresolved admissible lower corners:",unresolved[:5],flush=True)
                    return
        except OutOfTime:
            print("partial shell",g,"fully covered supports",jobs,"witnesses",wcount,
                  "time",round(monotonic()-start,1),flush=True)
            return
        print("complete lengthening support size",g,"supports",jobs,"all full triangle",
              "statistics",dict(stats-before),"witnesses",wcount,
              "time",round(monotonic()-start,1),flush=True)
run()
```
