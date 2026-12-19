```python
from collections import Counter
from functools import cache
from itertools import product
import networkx as nx

@cache
def trees(j):
    gs = [nx.empty_graph(1)] if j == 1 else nx.nonisomorphic_trees(j)
    out = []
    for g in gs:
        g = nx.convert_node_labels_to_integers(g)
        adj = tuple(tuple(g[i]) for i in range(j))
        col = nx.bipartite.color(g)
        out.append((adj, tuple(col[i] for i in range(j)), tuple(nx.center(g))))
    return out

def key(adj, cen, labels):
    def go(x,p):
        return labels[x],tuple(sorted(go(y,x) for y in adj[x] if y!=p))
    return min(go(x,-1) for x in cen)

# Bare two-coloured forest counts for the t=0 controls. Neither the
# components nor the vertices within a colour class are ordered.
@cache
def unmarked_components(maxj):
    H=Counter()
    for j in range(1,maxj+1):
        for adj,col,cen in trees(j):
            seen=set()
            for flip in range(2):
                lab=tuple(v^flip for v in col)
                k=key(adj,cen,lab)
                if k not in seen:
                    H[j-sum(lab),sum(lab)]+=1
                    seen.add(k)
    return H

def bare(r,s,c):
    hist=unmarked_components(r+s-c+1)
    @cache
    def coeff(i,j,k):
        if min(i,j)<0: return 0
        if not k: return int(i==j==0)
        tot=sum(m*coeff(i-u*x,j-u*y,k-u)
                for (x,y),m in hist.items() for u in range(1,k+1))
        assert tot%k==0
        return tot//k
    return coeff(r,s,c)

# In the early controls the t=1 tree has distinguished z copies, no z-loop,
# and enough high-degree budget for each side. At equal side sizes compare
# actual keys with reversed keys instead of just dividing the count by two.
def one_z_tree(r,s,e):
    raw=cap=fixed=orbits=0
    for adj,col,cen in trees(r+s):
        allowed=set()
        rev={}
        before=set()
        for flip in range(2):
            R=[i for i in range(len(adj)) if col[i]==flip]
            C=[i for i in range(len(adj)) if col[i]!=flip]
            if (len(R),len(C))!=(r,s): continue
            fits=(sum(max(0,len(adj[i])-4) for i in R)<=e-r and
                  sum(max(0,len(adj[i])-4) for i in C)<=e-s)
            for x,y in product(R,C):
                if y in adj[x]: continue
                labs=[(int(i in C),int(i in (x,y))) for i in range(r+s)]
                k=key(adj,cen,labs)
                before.add(k)
                if fits:
                    allowed.add(k)
                    if r==s:
                        rev[k]=key(adj,cen,[(1-a,b) for a,b in labs])
        raw+=len(before)
        cap+=len(allowed)
        if r==s:
            assert set(rev.values())==allowed
            fixed+=sum(k==rev[k] for k in allowed)
            orbits+=len({min(k,rev[k]) for k in allowed})
        else:
            orbits+=len(allowed)
    return raw,cap,fixed,orbits

for n in (10,11,12):
    pure=mixed=0
    for a in range(4,n//2+1):
        for b in range(a,n-a+1):
            t=n-a-b
            for c in range(1,n+t):
                h=n+t-c
                for q in range(max(0,3-t),h+1):
                    e=h-q-3*t
                    if e<b+t: continue
                    if t==0:
                        pure+=bare(b,a,c)
                    else:
                        assert t==1 and c==1
                        ans=one_z_tree(b+1,a+1,e)
                        mixed+=ans[-1]
                        print("t=1 control",n,"raw, capacity, reversal-fixed, final",ans,flush=True)
    print("order",n,"t=0, t=1, total",pure,mixed,pure+mixed,flush=True)

# Order 14: count necessary forest types by the actual location of the
# degree-five copy. Three successive filters, before choosing a matching:
# component excess, individual degree capacity, and strengthened leaf bound.
# The exceptional copy can be at z, but only on the high-in side.
H=[Counter() for _ in range(3)]
for j in range(5,11):
    for adj,col,cen in trees(j):
        dd=[{} for _ in H]
        for flip in range(2):
            R=[i for i in range(j) if col[i]==flip]
            C=[i for i in range(j) if col[i]!=flip]
            if len(R)>8 or len(C)>7: continue
            for ex in [-1]+C:
                if j+(ex>=0)>10: continue
                for zr,zc in product([-1]+R,[-1]+C):
                    if zr>=0 and zc in adj[zr]: continue
                    labs=[(int(i in C),int(i in (zr,zc)),int(i==ex)) for i in range(j)]
                    k=key(adj,cen,labs)
                    sig=(len(R),len(C),int(zr>=0),int(zc>=0),int(ex>=0),int(ex==zc and ex>=0))
                    dd[0][k]=sig
                    if any(not 0<=4-len(adj[i])<=6+(i==zr) for i in R): continue
                    if any(not 0<=4+(i==ex)-len(adj[i])<=5+(i==zc) for i in C): continue
                    dd[1][k]=sig
                    if j+(ex>=0)+sum(len(adj[i])==1 and i!=ex for i in range(j))<=10:
                        dd[2][k]=sig
        for hist,types in zip(H,dd):
            hist.update(types.values())
for flag in (0,1):
    want=(8,7,1,1,1,flag)
    counts=[]
    for hist in H:
        ordered=diagonal=0
        for sig,v in hist.items():
            rest=tuple(x-y for x,y in zip(want,sig))
            ordered+=v*hist[rest]
            if rest==sig: diagonal+=v
        assert (ordered+diagonal)%2==0
        counts.append((ordered+diagonal)//2)
    print("order 14 exceptional",("A","z")[flag],
          "component bound / local degree capacity / leaf weight",counts,flush=True)
```
