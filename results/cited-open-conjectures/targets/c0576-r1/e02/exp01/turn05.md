```python
from itertools import combinations, permutations, product
from functools import lru_cache
from math import comb, gcd
from collections import Counter
import numpy as np
from time import monotonic

def mask(xs):
    return sum(1 << x for x in xs)

E = range(8)
B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = sorted(Q+[mask(s) for s in combinations(E,3)
              if not any(mask(s)&q == mask(s) for q in Q)])
L = [mask(s) for s in combinations(E,2)]
aut = []
for pi in permutations(range(4)):
    if {pi[0],pi[2]} != {0,2}:
        continue
    for flip in product(range(2),repeat=4):
        v = [pi[p%4]+4*((p//4)^flip[p%4]) for p in E]
        aut.append({h:mask(v[p] for p in E if h>>p&1) for h in H})
roots = [h for h in H if min(g[h] for g in aut)==h]

# A distinguished maximum-height hyperplane R consumes m units on
# [empty,E] and on each [p,E] with p in R. Track that mass at BOTH
# transitions of the line -> point -> global row bound.
@lru_cache(None)
def weights(T):
    d=len(T)
    us=set()
    def add(v):
        g=gcd(*v)
        if g:
            us.add(tuple(x//g for x in v))
    for lo in range(d):
        for hi in range(lo+1,d+1):
            for f in (lambda t:1,lambda t:t,lambda t:t-1,lambda t:t*t,
                      lambda t:comb(t,3),lambda t:(t-1)*(t-2)):
                add(tuple(f(t) if lo<=i<hi else 0 for i,t in enumerate(T)))
    if d<=4:
        for v in product(range(4),repeat=d):
            add(v)
    return np.array(sorted(us),dtype=np.int64)

@lru_cache(None)
def comps(cap,d):
    if d==1:
        return np.arange(cap+1,dtype=np.int64)[:,None]
    return np.concatenate([np.column_stack((np.full(len(tail),j,dtype=np.int64),tail))
                           for j in range(cap+1) for tail in [comps(cap-j,d-1)]])

def run(a,m,R):
    T=tuple(range(3,min(m,a+1-m)+1))
    if not T:
        return []
    d=len(T)
    t=np.array(T,dtype=np.int64)
    U=weights(T)
    f=np.array([comb(i,3) for i in T],dtype=np.int64)
    goal=comb(a-1,3)-comb(m,3)
    ON=[p for p in E if R>>p&1]
    OFF=[p for p in E if not R>>p&1]
    top={h:min(m,a+int((h&R).bit_count()==2)-m) for h in H if h!=R}
    strong=(t>a-m).astype(np.int64)
    def avail(rows,S):
        for j in range(d-1,-1,-1):
            n=sum(v>=T[j] for h,v in top.items() if h&S==S)
            rows=rows[rows[:,j:].sum(axis=1)<=n]
        return rows
    def support(rows):
        return (U@rows.T).max(axis=1)
    def filter_rows(rows,A,b):
        for k in range(0,len(A),24):
            if len(rows)==0:
                break
            rows=rows[np.all(rows@A[k:k+24].T<=b[k:k+24],axis=1)]
        return rows
    lines={}
    for l in L:
        cap=a-1-(m-1 if l&R==l else 0)
        rows=avail(comps(min(6,cap//2),d),l)
        lines[l]=rows[rows@(t-1)<=cap]
    ls={l:support(rows) for l,rows in lines.items()}
    pts={}
    for p in E:
        inside=p in ON
        pairs=[(q,ls[(1<<p)|(1<<q)]) for q in E if p!=q]
        vmax=np.maximum.reduce([v for _,v in pairs])
        rhs=a*vmax
        if inside:
            rhs=np.minimum(rhs,m*np.maximum.reduce([v for q,v in pairs if q in ON])
                              +(a-m)*vmax)
        lim=min(17,int(rhs[np.where((U==np.ones(d,dtype=int)).all(axis=1))[0][0]])//3)
        rows=avail(comps(lim,d),1<<p)
        rows=filter_rows(rows,U*t,rhs)
        rows=filter_rows(rows,2*U,sum(v for q,v in pairs))
        if inside:
            # Any other plane through p must extend outside R, and a
            # strong plane meets one more point of R besides p.
            rows=filter_rows(rows,U,sum(v for q,v in pairs if q in OFF))
            rows=filter_rows(rows,U*strong,sum(v for q,v in pairs if q in ON))
        pts[p]=rows
    ps={p:support(rows) for p,rows in pts.items()}
    vmax=np.maximum.reduce(list(ps.values()))
    rhs=m*np.maximum.reduce([ps[p] for p in ON])+(a-m)*vmax
    # Enumerate global rows recursively, avoiding the full 41-flat simplex.
    A=np.vstack([U*t,3*U,2*U*strong,U*strong])
    b=np.concatenate([rhs,sum(ps.values()),sum(ps[p] for p in ON),
                      sum(v for l,v in ls.items() if l&R==l)])
    # Last block: each strong plane meets R in exactly one line.
    good=[]
    def visit(j,left,r,score):
        if j<0:
            if score>goal:
                good.append(tuple(r))
            return
        col=A[:,j]
        where=col>0
        nmax=min(sum(v>=T[j] for v in top.values())-sum(r),
                 int(np.min(left[where]//col[where])))
        for n in range(nmax+1):
            r[j]=n
            visit(j-1,left-n*col,r,score+n*int(f[j]))
            r[j]=0
    visit(d-1,b,[0]*d,0)

    # A proposed global row also bounds every point row componentwise.
    # This second pass charges the mass inside R only to point rows that
    # the proposed multiplicities can actually accommodate.
    ret=[]
    for r in good:
        s=np.array(r)
        pv=[support(rows[(rows<=s).all(axis=1)]) for rows in pts.values()]
        vmax=np.maximum.reduce(pv)
        if np.any(U@(t*s)>m*np.maximum.reduce([pv[p] for p in ON])+(a-m)*vmax):
            continue
        if np.any(2*U@(strong*s)>sum(pv[p] for p in ON)):
            continue
        ret.append(tuple((v,int(n)) for v,n in zip(T,r) if n))
    return ret

print("root representatives (element bit masks):",roots,flush=True)
start=monotonic()
for a in range(7,17):
    results=[]
    for m in range(3,a-1):
        for R in roots:
            rows=run(a,m,R)
            if rows:
                results.extend((m,R,r) for r in rows)
    print("a",a,"remaining (distinguished height,root orbit,multiset) cases",
          len(results),"by height",dict(Counter(m for m,R,r in results)),
          "first four",results[:4],"seconds",round(monotonic()-start,1),flush=True)
    if monotonic()-start>140:
        break
```
