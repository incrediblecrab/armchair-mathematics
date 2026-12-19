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

# Recompute the anchored derivative bounds in the bounding box of
# the first filter's 486 survivors (largest p was 39).
D = {}
for k in range(3,0,-1):
    for j in range(k+1):
        i = k-j
        for x in range(1,40):
            for y in range(1,40):
                u = M(x+2*i,y+2*j,8-2*k)
                if x>1:
                    u=min(u,D[i,j,x-1,y]+(D[i+1,j,x-1,y] if k<3 else 0))
                if y>1:
                    u=min(u,D[i,j,x,y-1]+(D[i,j+1,x,y-1] if k<3 else 0))
                D[i,j,x,y]=u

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
grp={}
for z,nb in enumerate(N):
    grp.setdefault(nb,[]).append(z)
grp=list(grp.values())
adj=[sum(1<<j for j,h in enumerate(grp) if N[g[0]]>>h[0]&1) for g in grp]
assert (len(V),len(grp),sum(m.bit_count() for m in adj)//2)==(694,529,31307)

# A smaller LP: cover every conflict edge with actual cliques.
# Three greedy extension orders diversify the cliques without a catalogue cutoff.
cl=set()
for i,nb in enumerate(adj):
    for j in bits(nb&((1<<i)-1)):
        common=nb&adj[j]
        for mode in range(3):
            rem=common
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
ones=np.ones(len(cl))
print("LP clique rows, nonzeros, setup seconds:",len(cl),len(r),round(monotonic()-start,1),flush=True)

def optimize(p,q):
    w=np.array([sum(comb(p,V[i][1])*comb(q,V[i][2]) for i in g)
                for g in grp],dtype=np.int64)
    best=0
    chosen=0
    nodes=0
    rootupper=None
    def rec(active,selected,value):
        nonlocal best,chosen,nodes,rootupper
        if not active:
            if value>best:
                best,chosen=value,selected
            return
        if monotonic()-start>235:
            raise TimeoutError
        ids=list(bits(active))
        sub=A[:,ids]
        lp=linprog(-w[ids],A_ub=sub,b_ub=ones,bounds=(0,1),method="highs")
        assert lp.success,lp.message
        nodes+=1
        scale=10**6
        price=np.maximum(0,np.rint(-scale*lp.ineqlin.marginals).astype(np.int64))
        deficit=np.maximum(0,scale*w[ids]-sub.T@price)
        upper=value+int(price.sum()+deficit.sum())//scale
        if rootupper is None:
            rootupper=upper
        if upper<=best:
            return
        x=dict(zip(ids,lp.x))
        for order in (sorted(ids,key=lambda i:(x[i],w[i]),reverse=True),
                      sorted(ids,key=lambda i:(x[i]*w[i],x[i]),reverse=True)):
            rem=active
            take=selected
            score=value
            for i in order:
                if rem>>i&1:
                    take|=1<<i
                    score+=int(w[i])
                    rem &= ~adj[i]
            if score>best:
                best,chosen=score,take
        assert best<=rootupper
        if upper<=best:
            return
        frac=[i for i in ids if 1e-8<x[i]<1-1e-8]
        i=max(frac or ids,key=lambda i:(min(x[i],1-x[i]),(active&adj[i]).bit_count(),w[i]))
        drop=active^(1<<i)
        rec(drop&~adj[i],selected|(1<<i),value+int(w[i]))
        rec(drop,selected,value)
    complete=True
    try:
        rec(sum(1<<i for i in range(len(grp)) if w[i]),0,0)
    except TimeoutError:
        complete=False
    picked=[z for i in bits(chosen) for z in grp[i] if comb(p,V[z][1])*comb(q,V[z][2])]
    mask=sum(1<<z for z in picked)
    assert all(not N[z]&mask for z in picked)
    caps={}
    for z in picked:
        u,a,b=V[z]
        c,d=caps.get(u,(0,0))
        caps[u]=max(a,c),max(b,d)
    assert all(a+b<=3 for a,b in caps.values())
    assert all(a+c<=H[u][v] and b+d<=8-wt[u]-wt[v]+H[u][v] and
               max(0,p-a-c)+wt[u&v]>=p and max(0,q-b-d)+8-wt[u|v]>=q
               for u,(a,b) in caps.items() for v,(c,d) in caps.items())
    filled=sum(L(p,a)*L(q,b) for a,b in caps.values())
    assert filled>=best and (not complete or filled==best)
    if filled>M(p,q,8):
        print("WITNESS (p,q,score,nine splits):",p,q,filled,splits(p,q,8))
        print("Trace, max holes, max ones; low bit first:",
              sorted((u,a,b) for u,(a,b) in caps.items()),flush=True)
        raise SystemExit
    return filled, best if complete else rootupper,nodes,complete

seed={(2,2):480,(3,2):647,(3,3):820,(4,2):868,(4,3):1040,
      (5,2):1130,(4,4):1303,(5,3):1352,(6,2):1456}
S={}
new=[]
remaining=[]
stopped=False
counts=Counter()
for total in range(2,79):
    for p in range((total+1)//2,min(39,total-1)+1):
        q=total-p
        m=M(p,q,8)
        if q==1:
            upper=m
        else:
            upper=min(S[p-1,q]+D[1,0,p-1,q],S[p,q-1]+D[0,1,p,q-1])
        if (p,q) in seed:
            assert upper>=seed[p,q]
            upper=seed[p,q]
            counts["previous exact"]+=1
        elif upper>m and not stopped:
            best,cert,nodes,complete=optimize(p,q)
            if cert is not None:
                upper=min(upper,cert)
            if complete:
                new.append((p,q,best,m,nodes))
                counts["new exact"]+=1
            else:
                stopped=True
                print("time stop p,q,feasible,upper,M,nodes:",p,q,best,upper,m,nodes,flush=True)
        else:
            counts["bound only"]+=1
        if upper>m:
            remaining.append((p,q,m,upper))
        S[p,q]=S[q,p]=upper
    if new and total%5==0 and not stopped:
        print("through n, solved, seconds:",total+8,len(new),round(monotonic()-start,1),flush=True)
print("new exact results (p,q,unsaturated maximum,M,nodes):",new)
print("counts:",dict(counts))
print("uncertified pairs after injecting exact scores:",len(remaining),remaining)
```
