```python
from itertools import combinations, permutations
from time import monotonic
from math import comb, gcd
import numpy as np

start = monotonic()
E = 127
def mask(s): return sum(1 << (int(i)-1) for i in s)
T = list(map(mask, ("123","145","167","246","257","347","356")))
U = [E^x for x in T]
P = T+U
pt = [1<<i for i in range(7)]
L = [i|j for i,j in combinations(pt,2)]
color = [next(i for i,t in enumerate(T) if t&l==l) for l in L]
inside = np.array([[int(l&p==l) for l in L] for p in P])
inc = np.array([[int(bool(p&i)) for i in pt] for p in P])
lineinc = np.array([[int(bool(l&i)) for i in pt] for l in L])
LP = [list(np.flatnonzero(row)) for row in inside.T]
match = [[(i,j) for i,j in combinations(range(21),2) if L[i]|L[j]==u and not L[i]&L[j]] for u in U]
aut = []
for pi in permutations(pt):
    images = [sum(pi[i] for i,x in enumerate(pt) if x&t) for t in T]
    if set(images)==set(T): aut.append([T.index(x) for x in images])
aut = np.array(aut)
assert len(aut)==168
def c2(x): return x*(x-1)//2
def c3(x): return x*(x-1)*(x-2)//6

rows = [[i,7+i] for i in range(7)]+LP
rows += [list(np.flatnonzero(inc[:7,i])) for i in range(7)]
rows += [list(7+np.flatnonzero(inc[7:,i])) for i in range(7)]
mat = np.array([[int(i in row) for i in range(14)] for row in rows])
colrows = [np.flatnonzero(mat[:,i]) for i in range(14)]
I = np.arange(14)

def color_reps(a):
    # Each point lies on three Fano triples, whose residual pairs partition
    # E-p. Thus 2*sum(s_i : p in T_i) <= a. Every orbit has s_0 maximal.
    seen = set()
    def descend(pre, budget):
        j = len(pre)
        if j==7:
            if pre not in seen:
                orbit=set(map(tuple,np.array(pre)[aut]))
                seen.update(x for x in orbit if x[0]==max(x))
                yield pre,len(orbit)
            return
        hi = min(budget[k] for k in np.flatnonzero(inc[j]))
        if j: hi=min(hi,pre[0])
        for x in range(hi+1):
            yield from descend(pre+(x,),budget-x*inc[j])
    yield from descend((),np.full(7,a//2))

class TimeUp(Exception): pass
bad = []
def search(a,s):
    cs=s[color]
    star=(inside*cs)@lineinc
    base=cs@lineinc
    lo=np.r_[2*s,[max(star[7+j].max(),max(cs[x]+cs[y] for x,y in mm))
                  for j,mm in enumerate(match)]]
    hi=np.array([a-max((base-star[j])[inc[j].astype(bool)]) for j in I])
    rhs=np.r_[np.full(7,a),a+2*cs,np.full(7,a),np.full(7,2*a)]
    if np.any(mat@lo>rhs) or np.any(lo>hi): return 0,0
    z=np.arange(a+1)
    # Q = q0 - sum f_j(b_j); V = v0 - sum g_j(b_j).
    f=c3(z)[None,:]-(inside@c2(cs))[:,None]*z
    g=(z**3)[None,:]-3*(inside@(cs**2))[:,None]*z
    q0=int(c3(a-1)-(a+3)*c2(cs).sum()-4*c3(cs).sum())
    v0=int(a**3-3*a*(cs**2).sum()-4*(cs**3).sum())
    # To have Q<0 and V>0 requires, for all p,q>=0,
    # sum(p*f_j-q*g_j) >= p*(q0+1)-q*(v0-1).
    slopes=[(1,0),(0,1),(6,1)]
    for j in range(3,a+1):
        den,num=j**3,int(c3(j))
        d=gcd(den,num)
        slopes.append((den//d,num//d))
    pp,qq=np.array(slopes).T
    target=pp*(q0+1)-qq*(v0-1)
    score=pp[:,None,None]*f-qq[:,None,None]*g
    table=np.zeros((len(slopes),14,a+1,a+1),dtype=np.int64)
    for k in range(a+1):
        table[:,:,k,k:]=np.maximum.accumulate(score[:,:,k:],axis=2)
    stack=[(lo[None,:],hi[None,:])]
    nodes=0
    while stack:
        if monotonic()-start>248: raise TimeUp
        low,high=stack.pop()
        nodes+=len(low)
        slack=rhs[None,:]-low@mat.T
        high=np.minimum(high,low+np.stack([slack[:,idx].min(axis=1) for idx in colrows],axis=1))
        ok=(high>=low).all(axis=1)
        low,high=low[ok],high[ok]
        if not len(low): continue
        for j in range(len(slopes)):
            ok=table[j,I,low,high].sum(axis=1)>=target[j]
            if not ok.all(): low,high=low[ok],high[ok]
            if not len(low): break
        if not len(low): continue
        widths=high-low
        split=np.argmax(widths,axis=1)
        done=widths[np.arange(len(low)),split]==0
        for b in low[done]:
            Q=q0-int(f[I,b].sum()); V=v0-int(g[I,b].sum())
            assert Q<0 and V>0
            bad.append((a,tuple(map(int,s)),tuple(map(int,b)),V,Q))
            if len(bad)<=5: print("outer survivor",bad[-1],flush=True)
        low,high,split=low[~done],high[~done],split[~done]
        if not len(low): continue
        ii=np.arange(len(low))
        mid=(low[ii,split]+high[ii,split])//2
        high1=high.copy(); high1[ii,split]=mid
        low2=low.copy(); low2[ii,split]=mid+1
        for low3,high3 in ((low,high1),(low2,high)):
            for k in range(0,len(low3),256):
                stack.append((low3[k:k+256],high3[k:k+256]))
        # Coalesce small sibling batches, without changing the box partition.
        if len(stack)>=2 and len(stack[-1][0])+len(stack[-2][0])<=256:
            (l1,h1),(l2,h2)=stack.pop(),stack.pop()
            stack.append((np.vstack((l1,l2)),np.vstack((h1,h2))))
    return nodes,1

for a in range(1,25):
    before=len(bad)
    nrep=nroot=nodes=0
    try:
        for s,mult in color_reps(a):
            if monotonic()-start>248: raise TimeUp
            nrep+=1
            count,root=search(a,np.array(s))
            nroot+=root
            nodes+=count
    except TimeUp:
        print("stopped during a =",a,"after",nrep,"color orbits;",len(bad)-before,"outer survivors so far")
        break
    print("complete a =",a,"pair-color orbits",nrep,"feasible roots",nroot,
          "boxes",nodes,"outer negative survivors (representative colors)",len(bad)-before,
          "seconds",round(monotonic()-start,1),flush=True)
    if bad: break
```
