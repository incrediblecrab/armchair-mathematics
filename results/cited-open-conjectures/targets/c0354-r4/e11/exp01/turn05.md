```python
from math import comb
from functools import cache
from collections import Counter
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

start = monotonic()

@cache
def L(d,h):
    return sum(comb(d,k) for k in range(min(d,h)+1))

@cache
def K(t,e):
    return (1 << (e%2))*L(t+2*(e//2),e//2)

def splits(p,q,s):
    return [K(p,e)*K(q,s-e) for e in range(s+1)]

@cache
def M(p,q,s):
    return max(splits(p,q,s))

# Recover all 211 survivors BEFORE injecting any slack-eight search results.
D={}
for k in range(3,-1,-1):
    for j in range(k+1):
        i=k-j
        for x in range(1,40):
            for y in range(1,40):
                c=[]
                if k or min(x,y)==1:
                    c.append(M(x+2*i,y+2*j,8-2*k))
                if x>1:
                    c.append(D[i,j,x-1,y]+(D[i+1,j,x-1,y] if k<3 else 0))
                if y>1:
                    c.append(D[i,j,x,y-1]+(D[i,j+1,x,y-1] if k<3 else 0))
                D[i,j,x,y]=min(c)
pairs=sorted(((p,q) for p in range(1,40) for q in range(1,p+1)
              if D[0,0,p,q]>M(p,q,8)),key=lambda t:(sum(t),t))
assert len(pairs)==211

def bits(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

wt=[u.bit_count() for u in range(256)]
prefix=[[wt[u&((1<<k)-1)] for k in range(9)] for u in range(256)]
H=[[max(a+b-k for k,(a,b) in enumerate(zip(prefix[u],prefix[v])))
    for v in range(256)] for u in range(256)]
V=[(u,a,b) for u in range(256) for a in range(4) for b in range(4-a)
   if 2*a<=H[u][u] and 2*b<=8-2*wt[u]+H[u][u]]
N=[0]*len(V)
for z,(u,a,b) in enumerate(V):
    for t in range(z):
        v,c,d=V[t]
        if (a+c>H[u][v] or b+d>8-wt[u]-wt[v]+H[u][v] or
            (u==v and max(a,c)+max(b,d)>3)):
            N[z]|=1<<t
            N[t]|=1<<z
by_nb={}
for z,nb in enumerate(N):
    by_nb.setdefault(nb,[]).append(z)
grp=list(by_nb.values())
adj=[sum(1<<j for j,h in enumerate(grp) if N[g[0]]>>h[0]&1) for g in grp]
cl=set()
for i,nb in enumerate(adj):
    for j in bits(nb&((1<<i)-1)):
        for mode in range(3):
            rem=nb&adj[j]
            c=(1<<i)|(1<<j)
            while rem:
                if mode==0:
                    t=(rem&-rem).bit_length()-1
                elif mode==1:
                    t=rem.bit_length()-1
                else:
                    t=max(bits(rem),key=lambda v:(rem&adj[v]).bit_count())
                c|=1<<t
                rem &= adj[t]
            cl.add(c)
cl=sorted(cl)
r,c=zip(*((i,j) for i,m in enumerate(cl) for j in bits(m)))
A=coo_matrix((np.ones(len(r),dtype=np.int64),(r,c)),
             shape=(len(cl),len(grp))).tocsc()
assert len(cl)==67684
# Reuse useful clique inequalities between parameter pairs. Every subset
# of these rows, with singleton deficits paid, certifies a valid upper bound.
pool=set()
ones=np.ones(len(cl))
scale=10**6

def check(p,q,caps):
    assert all(0<=a and 0<=b and a+b<=3 for a,b in caps.values())
    for u,(a,b) in caps.items():
        for v,(c,d) in caps.items():
            assert a+c<=H[u][v] and b+d<=8-wt[u]-wt[v]+H[u][v]
            assert max(0,p-a-c)+wt[u&v]>=p
            assert max(0,q-b-d)+8-wt[u|v]>=q
    return sum(L(p,a)*L(q,b) for a,b in caps.values())

def truncated(p,q,h):
    k=4-h
    mask=(1<<(2*h))-1
    caps={}
    for u in range(256):
        a=wt[u&mask]-h
        b=k-wt[u&~mask]
        if u==mask:
            if comb(p,h)*L(q,k)<=L(p,h)*comb(q,k):
                a-=1
            else:
                b-=1
        if min(a,b)>=0:
            caps[u]=a,b
    score=L(p+2*h,h)*L(q+2*k,k)-min(comb(p,h)*L(q,k),L(p,h)*comb(q,k))
    assert score==sum(L(p,a)*L(q,b) for a,b in caps.values())
    return score,h,caps

def optimize(p,q):
    baseline,_,caps=max((truncated(p,q,h) for h in range(5)),key=lambda v:v[0])
    assert check(p,q,caps)==baseline
    best=baseline
    chosen=0
    nodes=0
    w=np.array([sum(comb(p,V[i][1])*comb(q,V[i][2]) for i in g)
                for g in grp],dtype=np.int64)

    def visit(active,selected,value):
        nonlocal best,chosen,nodes
        if not active:
            if value>best:
                best,chosen=value,selected
            return
        nodes+=1
        if monotonic()-start>252:
            raise TimeoutError
        ids=list(bits(active))
        activeA=A[:,ids]
        for reduced in ([True,False] if pool else [False]):
            rows=sorted(pool) if reduced else None
            sub=activeA[rows,:] if reduced else activeA
            lp=linprog(-w[ids],A_ub=sub,b_ub=ones[:sub.shape[0]],
                       bounds=(0,1),method="highs")
            assert lp.success,lp.message
            price=np.maximum(0,np.rint(-scale*lp.ineqlin.marginals).astype(np.int64))
            assert int(price.max())<10**13 and int(w.max())<10**6
            # At most 67,684 prices, each counted once per vertex:
            # every component and total below is strictly within int64.
            deficit=np.maximum(0,scale*w[ids]-sub.T@price)
            upper=value+(int(price.sum())+int(deficit.sum()))//scale
            if not reduced:
                pool.update(np.flatnonzero(price).tolist())
            if upper<=best:
                return
        x=dict(zip(ids,lp.x))
        rem=active
        take=selected
        score=value
        for i in sorted(ids,key=lambda i:(x[i],w[i]),reverse=True):
            if rem>>i&1:
                take|=1<<i
                score+=int(w[i])
                rem &= ~adj[i]
        if score>best:
            best,chosen=score,take
        if upper<=best:
            return
        frac=[i for i in ids if 1e-8<x[i]<1-1e-8]
        i=max(frac or ids,key=lambda i:(min(x[i],1-x[i]),(active&adj[i]).bit_count(),w[i]))
        drop=active^(1<<i)
        visit(drop&~adj[i],selected|(1<<i),value+int(w[i]))
        visit(drop,selected,value)

    visit(sum(1<<i for i in range(len(grp)) if w[i]),0,0)
    if chosen:
        caps={}
        for i in bits(chosen):
            for z in grp[i]:
                u,a,b=V[z]
                if comb(p,a)*comb(q,b):
                    c,d=caps.get(u,(0,0))
                    caps[u]=max(a,c),max(b,d)
        assert check(p,q,caps)==best
    if best>M(p,q,8):
        print("WITNESS: p,q,score,nine splits:",p,q,best,splits(p,q,8))
        print("occupied trace integer (low bit first), max holes, max ones:",
              sorted((u,a,b) for u,(a,b) in caps.items()),flush=True)
        raise SystemExit
    return best,baseline,nodes

res=[]
for idx,(p,q) in enumerate(pairs):
    try:
        best,base,nodes=optimize(p,q)
    except TimeoutError:
        print("timeout at index,p,q:",idx,p,q,flush=True)
        break
    res.append((p,q,best,M(p,q,8),base,nodes))
    if (idx+1)%40==0:
        print("exact pairs completed, last p/q, elapsed:",idx+1,p,q,round(monotonic()-start,1),flush=True)

print("exact pairs, ties with M, node histogram:",len(res),sum(u==m for p,q,u,m,b,n in res),
      sorted(Counter(n for p,q,u,m,b,n in res).items()))
print("smallest five product gaps (gap,p,q,unsaturated,M):",
      sorted((m-u,p,q,u,m) for p,q,u,m,b,n in res)[:5])
print("exact scores above the truncated-product incumbents (p,q,unsat,M,incumbent):",
      [(p,q,u,m,b) for p,q,u,m,b,n in res if u>b])
```
