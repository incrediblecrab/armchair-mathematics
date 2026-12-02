```python
import os, tempfile, time
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="hive8-", dir=".")).resolve()
print("WORK", work, flush=True)
src = r'''
import itertools, math
from collections import Counter
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction

n = 8
V = [(i,j) for i in range(n+1) for j in range(n+1-i)]
vi = {v:k for k,v in enumerate(V)}
I = [v for v in V if min(*v,n-sum(v))>0]
D = [(1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1)]
def shift(v,k):
    a,b=D[k%6]
    return v[0]+a,v[1]+b
E=[]; H=[]; ei={}
for p in V:
    for k in range(3):
        q,r,t = (shift(p,j) for j in (k,k-1,k+1))
        if all(v in vi for v in (q,r,t)):
            ei[p,q]=ei[q,p]=len(E)
            E.append((p,q)); row=[0]*len(V)
            for v,a in ((p,1),(q,1),(r,-1),(t,-1)):
                row[vi[v]]=a
            H.append(row)
H=np.array(H,dtype=np.int64)
A=H[:,[vi[v] for v in I]]
B=np.zeros((2*len(I),len(E)),dtype=np.int64)
for j,p in enumerate(I):
    for k in range(6):
        B[2*j:2*j+2,ei[p,shift(p,k)]]=D[k]
assert A.shape==(84,21) and not (B@H).any()

# A mask bit marks a permitted positive gap, not a required positive gap.
sides=[[(i,0) for i in range(1,8)],
       [(8-i,i) for i in range(1,8)],
       [(0,8-i) for i in range(1,8)]]
blocked=[]
for side in sides:
    pairs=[[e for e,ends in enumerate(E) if v in ends] for v in side]
    assert all(len(p)==2 for p in pairs)
    blocked.append([sum(1<<e for k,p in enumerate(pairs) if not m>>k&1 for e in p)
                    for m in range(128)])
allE=(1<<84)-1
def wallmask(t):
    return blocked[0][t[0]]|blocked[1][t[1]]|blocked[2][t[2]]
rev=[int(f'{i:07b}'[::-1],2) for i in range(128)]
def canonical(t):
    u=tuple(rev[x] for x in t[::-1])
    return min(t,t[1:]+t[:1],t[2:]+t[:2],u,u[1:]+u[:1],u[2:]+u[:2])
def cost1(m):
    a=[0]+[i+1 for i in range(7) if m>>i&1]+[8]
    return sum((y-x)*(y-x-1)//2 for x,y in zip(a,a[1:]))
cost=list(map(cost1,range(128)))
def cohort(c):
    by={}
    for i,k in enumerate(cost): by.setdefault(k,[]).append(i)
    for a in range(128):
        for b in range(a,128):
            for d in by.get(c-cost[a]-cost[b],()):
                t=(a,b,d)
                if d>=a and t==canonical(t): yield t

def intvec(x):
    for den in (1,2,3,4,6,12,24,60,120):
        u=np.rint(x*den)
        if np.max(np.abs(x*den-u),initial=0)<1e-6 and np.max(np.abs(u),initial=0)<10**10:
            return u.astype(np.int64)
    f=[Fraction(float(v)).limit_denominator(10000) for v in x]
    q=math.lcm(*(v.denominator for v in f))
    return np.array([int(v*q) for v in f],dtype=object)

def maxsupport(t):
    # x is a nonnegative slack vector; y, capped at 1, detects its support.
    # A verified nonnegative dual stress certifies *all* omitted coordinates.
    ids=[i for i in range(84) if not wallmask(t)>>i&1]
    if not ids: return 0
    M=B[:,ids]; k=len(ids)
    if not np.any(M.sum(axis=1)): return sum(1<<i for i in ids)
    r=linprog(np.r_[np.zeros(k),-np.ones(k)],
        A_ub=np.c_[-np.eye(k),np.eye(k)],b_ub=np.zeros(k),
        A_eq=np.c_[M,np.zeros_like(M)],b_eq=np.zeros(42),
        bounds=[(0,None)]*k+[(0,1)]*k,method='highs')
    assert r.success,r.message
    x=intvec(r.x[:k]); p=intvec(-r.eqlin.marginals); stress=M.T@p
    assert min(x)>=0 and not (M@x).any() and min(stress)>=0
    assert all((u>0) != (v>0) for u,v in zip(x,stress))
    return sum(1<<i for i,v in zip(ids,x) if v>0)

def kernel(T):
    # Rank modulo a prime is a lower bound. Verified independent rational
    # lifts giving the missing nullity certify the rank over Q exactly.
    p=1009
    G=T.copy()%p
    h=0; piv=[]
    for j in range(21):
        a=np.flatnonzero(G[h:,j])
        if not len(a): continue
        i=h+int(a[0]); G[[h,i]]=G[[i,h]]
        w=(G[h]*pow(int(G[h,j]),-1,p))%p
        G=(G-G[:,j,None]*w)%p; G[h]=w
        piv.append(j); h+=1
    free=[j for j in range(21) if j not in piv]
    ans=[]
    for j in free:
        z=np.zeros(21,dtype=np.int64); z[j]=1; z[piv]=-G[:h,j]
        for den in range(1,33):
            v=(z*den+p//2)%p-p//2
            if not np.any(T@v):
                ans.append(v//math.gcd(*map(int,v))); break
        else:
            from sympy import Matrix
            return [np.array([int(a*math.lcm(*(int(b.q) for b in v))) for a in v],
                             dtype=np.int64) for v in Matrix(T.tolist()).nullspace()]
    return ans

def check(S):
    positive=np.array([S>>i&1 for i in range(84)],dtype=np.int64)
    K=kernel(A[positive==0])
    d=len(K)
    if d<2: return d,0
    moves=set()
    def test(v):
        if np.min(positive+A@v)>=0: moves.add(tuple(map(int,v)))
    for v in K:
        test(v);test(-v)
        if len(moves)>=3: return d,3
    for v,w in itertools.combinations(K,2):
        for a,b in itertools.product((-1,1),repeat=2): test(a*v+b*w)
        if len(moves)>=3: return d,3
    return d,len(moves)
'''
(work/"engine.py").write_text(src)
exec(src)
assert len(I)==21
co=list(cohort(19))
print("wall cost 19, dihedral representatives",len(co),flush=True)
start=time.monotonic()
hist=Counter()
miss=[]
with (work/"cost19.tsv").open("w") as out:
    for idx,t in enumerate(co):
        if time.monotonic()-start>235: break
        S=maxsupport(t)
        d,m=check(S)
        hist[d,m]+=1
        print(*t,hex(S),d,m,sep="\t",file=out)
        if d>=2 and m<3 and len(miss)<10: miss.append((t,hex(S),d,m))
print("processed",sum(hist.values()),"of",len(co),"histogram (lineality,nonzero moves capped at 3)",sorted(hist.items()))
print("unresolved examples",miss,"seconds",round(time.monotonic()-start,2))
```
