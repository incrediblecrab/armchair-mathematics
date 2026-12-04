```python
from itertools import combinations_with_replacement
from collections import Counter, defaultdict
from math import ceil
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

# Don't pick a lexicographic tie-breaker. Average over ALL packs of
# minimum total width T, taking only false bases and exactly 13 rows.
# The union of the rows is fixed by every single-coordinate transfer.
# At a donor coordinate i, a different row B is "dead" if no subset of B
# is sensitive at the shifted base. If exactly one row is dead, transfer i
# to it. This preserves T and is an involution on marked packs: at the
# reverse shift the old donor minus i is dead by old minimality, and
# everyone else has their old full true endpoint. Thus the transition
# flux between each pair of marked histogram types must balance exactly.

def matrix(rows,n):
    r,c,a = [],[],[]
    for k,row in enumerate(rows):
        for j,h in row.items():
            if h:
                r.append(k); c.append(j); a.append(h)
    return coo_matrix((a,(r,c)),shape=(len(rows),n)).tocsr()

# Independent necessary lower bound on the number of exterior hits from
# width-d endpoints into OTHER width-d rows, for k such rows. Bounds are
# on the actual count at the base, not on an invariant coloring.
def diagonal(d,k):
    V = [v for l in range(min(k,5)+1)
         for v in combinations_with_replacement(range(1,d+1),l)
         if sum(v)<=d+4]
    ids = {v:i for i,v in enumerate(V)}
    bounds = [(0,1)]*len(V)
    bounds[0]=(0,0)
    for a in range(1,d+1): bounds[ids[(a,)]]=(int(a==d),)*2
    rows,b,E = [],[],{}
    def le(dic,h):
        rows.append(dic); b.append(h)
    for i,v in enumerate(V):
        nbr = Counter()
        for a,count in Counter(v).items():
            rem=list(v); rem.remove(a)
            for x,num in ((a-1,a),(a+1,d-a)):
                u=tuple(sorted(rem+([x] if x else [])))
                if num and u in ids: nbr[ids[u]]+=num*count
        u=tuple(sorted(v+(1,)))
        if u in ids: nbr[ids[u]]+=(k-len(v))*d
        pos,neg=Counter({i:sum(nbr.values())-6}),Counter({i:2})
        for j,num in nbr.items():
            key=tuple(sorted((i,j)))
            if key not in E:
                z=E[key]=len(bounds); bounds.append((0,1))
                le({z:1,i:-1},0); le({z:1,j:-1},0)
            z=E[key]; pos[z]-=num; neg[z]-=num; neg[j]+=num
        le(pos,0); le(neg,2)
    # Minimize hits = scale * (1-p[(1,d)]) since full endpoint true.
    j=ids[(1,d)]
    M=matrix(rows,len(bounds))
    scale=k*(k-1)*d
    obj=np.zeros(len(bounds)); obj[j]=-scale
    res=linprog(obj,A_ub=M,b_ub=b,bounds=bounds,method='highs')
    if res.status!=0:
        return None
    # Certify lower bound using an approximate multiplier, but with all
    # rounding error included by exact minimization over the variable box.
    den=10**7
    lam=[max(0,round(-x*den)) for x in res.ineqlin.marginals]
    wt=[0]*len(bounds); wt[j]=-scale*den
    rhs=scale*den
    for h,row,B in zip(lam,rows,b):
        if h:
            rhs-=h*B
            for c,x in row.items(): wt[c]+=h*x
    rhs+=sum(h*(lo if h>=0 else hi) for h,(lo,hi) in zip(wt,bounds))
    return -((-rhs)//den)

lb={}
for d in range(2,7):
    for k in range(2,14):
        h=diagonal(d,k)
        if h is not None: lb[d,k]=h
    print("width",d,"audited diagonal lower bounds",
          [lb.get((d,k)) for k in range(2,14)],flush=True)

def population(T):
    hist=[]
    for ws in combinations_with_replacement(range(1,7),13):
        if sum(ws)==T and ws.count(1)<=2 and 2*T-ws.count(1)<=78:
            hist.append(tuple(ws.count(w) for w in range(1,7)))
    ids=set(hist)
    if not ids: return
    eq=[Counter()]; rhs=[1]
    ub=[]; bu=[]
    mu={h:i for i,h in enumerate(hist)}
    n=len(mu); edges={}
    for h in hist:
        i=mu[h]; eq[0][i]=1
        widths=[b for b in range(1,7) if h[b-1]]
        # hits[d,b]: all incidences blocked by width b into donor width d.
        # A dead row certainly produces a hit; do not assume converse.
        hit={}
        for d in widths:
            for b in widths:
                if d!=b or h[d-1]>=2:
                    hit[d,b]=n; n+=1
        for b in widths:
            ub.append({**{j:1 for (d,a),j in hit.items() if a==b},
                       i:-(6-b)*h[b-1]}); bu.append(0)
            if (b,b) in hit:
                m=h[b-1]
                for k in range(2,m+1):
                    val=lb.get((b,k),0)
                    if val:
                        ub.append({i:val*m*(m-1),hit[b,b]:-k*(k-1)}); bu.append(0)
        for d in widths:
            if d==1: continue
            row={i:-d*h[d-1]}
            usage={b:Counter({hit[d,b]:-1}) for b in widths if (d,b) in hit}
            for arity in (1,2):
                for bs in combinations_with_replacement(usage,arity):
                    if any(bs.count(b)+int(b==d)>h[b-1] for b in bs): continue
                    if d==2 and h[0]==2 and 1 not in bs: continue
                    if arity==1:
                        b,=bs
                        if b==6: continue
                        g=list(h)
                        g[d-1]-=1; g[d-2]+=1; g[b-1]-=1; g[b]+=1
                        g=tuple(g)
                        if g not in ids: continue
                        edges[h,d,b]=(n,(g,b+1,d-1))
                    row[n]=1
                    for b in bs: usage[b][n]+=1
                    n+=1
            eq.append(row); rhs.append(0)
            for u in usage.values():
                ub.append(u); bu.append(0)
    for key,(j,rev) in edges.items():
        if rev not in edges:
            eq.append({j:1}); rhs.append(0)
        elif key<rev:
            eq.append({j:1,edges[rev][0]:-1}); rhs.append(0)
    A=matrix(ub,n); B=matrix(eq,n)
    # Only numerical status for this coupled step; no Farkas audit here.
    res=linprog(np.zeros(n),A_ub=A,b_ub=bu,A_eq=B,b_eq=rhs,
                bounds=(0,None),method='highs',options={'time_limit':6})
    supp=[] if res.status!=0 else [h for h,i in mu.items() if res.x[i]>1e-8]
    print("T",T,"histograms",len(hist),"variables",n,"status",res.status,
          "positive histograms in returned solution",len(supp),
          "example",supp[:1],flush=True)

for T in range(24,41):
    population(T)
```
