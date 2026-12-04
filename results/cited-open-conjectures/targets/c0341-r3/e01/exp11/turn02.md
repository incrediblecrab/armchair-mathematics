```python
from itertools import product
from collections import Counter
from fractions import Fraction as F
from math import lcm
from time import monotonic
import random
import numpy as np
from scipy.optimize import linprog

rim = ([(x,0) for x in range(4)] + [(4,y) for y in range(4)] +
       [(x,4) for x in range(4,0,-1)] + [(0,y) for y in range(4,0,-1)])
M = [frozenset((t+s)%16 for t in b) for b in [(0,5,10,12,14),(0,5,7,12,14)] for s in range(16)]
T = [{rim[t] for t in m} for m in M]
rx = [M.index(frozenset((4-t)%16 for t in a)) for a in M]
ry = [M.index(frozenset((12-t)%16 for t in a)) for a in M]
def canon(a):
    choices=[]
    for z in (a,tuple((rx[u],rx[v]) for u,v in reversed(a))):
        for q in (z,tuple((ry[v],ry[u]) for u,v in z)):
            choices.extend(q[j:]+q[:j] for j in range(len(q)))
    return min(choices)
def shift(i,s): return i//16*16+(i+s)%16
def terms(c):
    return [{(x,y+4*r) for x,y in T[i]} for r,i in enumerate(c)]
def girth(a,r):
    n=len(a)*r; adj={}
    def edge(u,v):
        adj.setdefault(u,set()).add(v); adj.setdefault(v,set()).add(u)
    for c in range(n):
        X=4*c
        for y in range(8): edge((X,y),(X,y+1))
        for y in (0,4,8):
            for x in range(4): edge((X+x,y),((X+x+1)%(4*n),y))
        for k,t in enumerate(terms(a[c%len(a)])):
            for x,y in t: edge((X+2,4*k+2),((X+x)%(4*n),y))
    best=9
    for c,k in product(range(len(a)),range(2)):
        root=(4*c+2,4*k+2); layer={root}
        for d in range(1,best):
            layer={v for u in layer for v in adj[u]}
            if d%2 and root in layer:
                best=d; break
    return best

# Same seam transfer, compressed: condition on the three corner bits and
# two adjacent hub bits, then eliminate the three interiors of each side.
paths=[(1,2,3),(5,6,7),(9,10,11),(12,13,14),(15,16,17)]
S=np.arange(32)
I,J=np.broadcast_arrays(S[:,None],S[None,:])
def bit(x,i): return (x>>i)&1
def template(col,nxt):
    U,V=terms(col),terms(nxt)
    def ban(x,y):
        z=np.zeros((32,32),dtype=int)
        for k in range(2):
            if (x,y) in U[k]: z |= bit(I,3+k)
            if x==4 and (0,y) in V[k]: z |= bit(J,3+k)
        return z
    fixed=(bit(J,0) | (bit(J,1)<<4) | (bit(J,2)<<8) |
           (bit(I,3)<<18) | (bit(I,4)<<19))
    bad=np.zeros_like(fixed)
    for k in range(3): bad |= bit(J,k)&ban(4,4*k)
    avail=[]
    for k in range(2):
        b=[ban(4,4*k+i) for i in (1,2,3)]
        b[0] |= bit(J,k); b[2] |= bit(J,k+1)
        avail.append(7^(b[0]+2*b[1]+4*b[2]))
    for k in range(3):
        b=[ban(i,4*k) for i in (1,2,3)]
        b[0] |= bit(I,k); b[2] |= bit(J,k)
        avail.append(7^(b[0]+2*b[1]+4*b[2]))
    return fixed,bad.astype(bool),avail
opts=np.array([[bit(s,i) for i in range(3)] for s in (0,1,2,4,5)])
optm=np.array([0,1,2,4,5])
ok=(optm[None,:]&~np.arange(8)[:,None])==0
bits=np.arange(20)
neg=-10**15
def table(tmp,w):
    fixed,bad,avail=tmp; code=fixed.copy()
    val=sum(bit(fixed,i)*w[i] for i in (0,4,8,18,19))
    for ids,v in zip(paths,avail):
        score=opts@w[list(ids)]
        pick=np.where(ok,score,neg).argmax(axis=1)
        val+=score[pick][v]
        code|=optm[pick][v]<<ids[0]
    val[bad]=neg
    return val,code

def oracle(tmps,r,w):
    p=len(tmps)
    data=[table(t,w[20*k:20*k+20]) for k,t in enumerate(tmps)]
    dp=data[0][0]; parents=[]
    for j in range(1,p*r):
        z=dp[:,:,None]+data[j%p][0][None,:,:]
        parents.append(z.argmax(axis=1))
        dp=z.max(axis=1)
    start=int(dp.diagonal().argmax()); A=int(dp[start,start])
    end=start; counts=np.zeros((p,20),dtype=int)
    for j in range(p*r-1,-1,-1):
        prev=start if j==0 else parents[j-1][start,end]
        counts[j%p]+=bit(data[j%p][1][prev,end],bits)
        end=prev
    counts=counts.ravel()
    assert counts@w==A
    return A,counts

def exact_interval(a,r):
    p=len(a); d=20*p
    tmps=[template(c,a[(j+1)%p]) for j,c in enumerate(a)]
    # Orbit variables; every orbit by itself is independent.
    rows=list(r*np.eye(d,dtype=int))
    for it in range(450):
        B=np.array(rows)
        lp=linprog(-r*np.ones(d),A_ub=B,b_ub=np.ones(len(B)),method="highs-ds")
        assert lp.success
        w=np.rint(lp.x*10**8).astype(np.int64)
        A,row=oracle(tmps,r,w)
        if A<=10**8+d*r:
            break
        assert not any(np.array_equal(row,u) for u in B)
        rows.append(row)
    else:
        return None
    rats=[F(float(x)).limit_denominator(10000) for x in lp.x]
    den=lcm(*(x.denominator for x in rats))
    if den<=10**9:
        w=np.array([int(x*den) for x in rats],dtype=np.int64)
    A,_=oracle(tmps,r,w)
    W=r*int(w.sum()); lo=F(W,A)
    # A primal certificate: each row's multiplicity is spread over all
    # r translations of its actual independent set. Normalize its minimum
    # coverage exactly, so no numerical optimality assumption enters.
    support=[(F(float(-v)).limit_denominator(10**6),s)
             for v,s in zip(lp.ineqlin.marginals,B) if v < -1e-10]
    cov=[sum(lam*int(s[j]) for lam,s in support) for j in range(d)]
    assert min(cov)>0
    hi=r*sum(lam for lam,_ in support)/min(cov)
    assert lo<=hi
    return lo,hi,W,A,w.tolist(),it+1

rng=random.Random(7403)
groups=[]
for p,du,dv,r in [(1,0,0,3),(1,0,0,2),(2,8,8,2),(2,0,8,2),
                     (4,4,4,1),(4,4,-4,1)]:
    pool=sorted({canon(tuple((shift(u,z*du),shift(v,z*dv)) for z in range(p)))
                 for u,v in product(range(32),repeat=2)})
    rng.shuffle(pool)
    groups.append([(p,du,dv,r,a) for a in pool])
# Interleave periods, so every family gets full-weight optimization.
tasks=[group[i] for i in range(max(map(len,groups))) for group in groups if i<len(group)]
start=monotonic(); stats={}; winners={}; hist=Counter()
for p,du,dv,r,a in tasks:
    if monotonic()-start>235: break
    key=(p,du,dv,r)
    st=stats.setdefault(key,Counter())
    g=girth(a,r); st["g"+str(g)]+=1
    if g!=7: continue
    ans=exact_interval(a,r)
    if ans is None:
        st["iteration_cap"]+=1; continue
    lo,hi,W,A,w,it=ans
    st["exact_chi"]+=int(lo==hi)
    st["upper_le_5/2"]+=int(hi<=F(5,2))
    st["positive"]+=int(2*W>5*A)
    if lo==hi: hist[lo]+=1
    if key not in winners or lo>winners[key][0]:
        winners[key]=(lo,hi,a,W,A,w)
    if lo>F(5,2): break
for key,st in stats.items():
    print("period,steps,repeats",key,dict(st))
    if key in winners:
        lo,hi,a,W,A,w=winners[key]
        print("  largest lower bound",str(lo),"upper",str(hi),"array",a,
              "W,A",W,A,"weights",w)
print("exact chi histogram",[(str(v),n) for v,n in sorted(hist.items())])
print("seconds",round(monotonic()-start,1),flush=True)
```
