```python
from itertools import combinations, combinations_with_replacement
from collections import Counter
from fractions import Fraction as Q
from math import comb
import numpy as np
from scipy.optimize import linprog

# Vertices 4i,...,4i+3 form class i. A template row is
# (both, left-only, right-only, neither); forbid left -> right.
E = [(u,v) for u,v in combinations(range(20),2) if u//4 != v//4]
FULL = (1 << 20)-1
def rows(h):
    return [(h,a,4-h-a-x,x) for x in range(5-h) for a in range(5-h-x)]

def templates(hall):
    for h in (range(1,5) if hall else [0]):
        for first in (rows(h) if hall else [None]):
            for rest in combinations_with_replacement(rows(0),4 if hall else 5):
                p = (first,)+rest if hall else rest
                x = sum(q[3] for q in p)
                if (x != h-1 if hall else x > 3):
                    continue
                a,b = (sum(q[i] for q in p) for i in (1,2))
                if a>b or (not hall and not a):
                    continue
                if a==b:
                    rev = tuple((d,c,b0,z) for d,b0,c,z in p)
                    canon = (rev[0],)+tuple(sorted(rev[1:],key=rowkey)) if hall else tuple(sorted(rev,key=rowkey))
                    if p>canon:
                        continue
                yield p

def rowkey(q):
    return (q[3],q[1])

def minimize(p):
    L=R=0
    for i,(h,a,b,x) in enumerate(p):
        for j in range(h+a):
            L |= 1<<(4*i+j)
        for j in list(range(h))+list(range(h+a,h+a+b)):
            R |= 1<<(4*i+j)
    deg=[0]*20
    adj=[0]*20  # arcs whose orientations may still be reversed
    bits=0
    for j,(u,v) in enumerate(E):
        uv = not (L>>u & R>>v & 1)
        vu = not (L>>v & R>>u & 1)
        assert uv or vu
        fwd = uv and (not vu or (v//4-u//4)%5 in (1,2))
        s,t=(u,v) if fwd else (v,u)
        deg[s]+=1
        if uv and vu: adj[s] |= 1<<t
        if fwd: bits |= 1<<j
    # Residual path cancellation for the integral edge-tail assignment flow.
    # A path reversal transfers one degree from its start to its end.
    # When no path goes from d to <=d-2, this flow minimizes EVERY convex
    # degree cost: decompose any alternative's reversed arcs into paths
    # from net losers to net gainers and cycles, and compare increments.
    while True:
        order=sorted(range(20),key=deg.__getitem__)
        changed=False
        for s in reversed(order):
            if deg[s]-deg[order[0]]<2: break
            low=0
            for v in order:
                if deg[v]>deg[s]-2: break
                low |= 1<<v
            seen=front=1<<s
            layers=[front]
            while front:
                nxt=0
                while front:
                    m=front & -front
                    front-=m
                    nxt |= adj[m.bit_length()-1]
                front=nxt & ~seen
                if front & low: break
                seen |= front
                layers.append(front)
            if not front: continue
            end=((front & low) & -(front & low)).bit_length()-1
            v=end
            for layer in reversed(layers):
                while layer:
                    m=layer & -layer
                    layer-=m
                    u=m.bit_length()-1
                    if adj[u]>>v & 1: break
                else: raise AssertionError("broken residual path")
                adj[u] ^= 1<<v
                adj[v] |= 1<<u
                j=INDEX[min(u,v),max(u,v)]
                bits ^= 1<<j
                v=u
            assert v==s
            deg[s]-=1
            deg[end]+=1
            changed=True
            break
        if not changed: break
    chk=[0]*20
    for j,(u,v) in enumerate(E):
        s,t=(u,v) if bits>>j & 1 else (v,u)
        assert not (L>>s & R>>t & 1)
        chk[s]+=1
    assert chk==deg and sum(deg)==160
    hist=tuple(sum(abs(d-8)==t for d in deg) for t in range(9))
    return hist,bits,L,R

INDEX={e:j for j,e in enumerate(E)}
H={}
C=[]
for hall in (True,False):
    count=0
    for p in templates(hall):
        hist,bits,L,R=minimize(p)
        if hall:
            assert L.bit_count()+R.bit_count()==21
            H.setdefault(hist,(p,bits,L,R))
        else:
            C.append((p,hist))
        count+=1
    print("Hall" if hall else "cut",count,"templates;",
          len(H) if hall else len({h for p,h in C}),"distinct minimizing histograms",flush=True)

# w(t)=y[0]+sum_{j=0}^7 y[j+1]*(t-j)_+, y>=0.
def features(h):
    return (sum(h),)+tuple(sum(max(t-j,0)*v for t,v in enumerate(h)) for j in range(8))
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
binhist=tuple(Q(20*(1 if t==0 else 2)*comb(16,8+t),2**16) for t in range(9))
obj=features(binhist)
hs=sorted(H)
A=[features(h) for h in hs]
res=linprog(list(map(float,obj)),A_ub=-np.array(A),b_ub=-np.ones(len(A)),bounds=(0,None),method="highs")
assert res.success
rat=lambda x: Q(float(x)).limit_denominator(10**8)
y=tuple(map(rat,res.x))
dual=tuple(rat(-v) for v in res.ineqlin.marginals)
assert min(y)>=0 and min(dual)>=0 and min(dot(a,y) for a in A)>=1
assert all(sum(z*a[j] for z,a in zip(dual,A))<=obj[j] for j in range(9))
assert sum(dual)==dot(obj,y)
w=tuple(y[0]+sum(y[j+1]*max(0,t-j) for j in range(8)) for t in range(9))
print("Hall sharp binomial objective",str(sum(dual)),"w",*[str(v) for v in w])
for h,z in zip(hs,dual):
    if z:
        p,bits,L,R=H[h]
        print("Hall dual witness",str(z),h,hex(bits),hex(L),hex(R))
cheap=Counter()
mins={}
for p,h in C:
    cost=dot(h,w)
    a=sum(q[1] for q in p)
    x=sum(q[3] for q in p)
    if cost<1:
        cheap[x,a]+=1
        mins[x,a]=min(mins.get((x,a),1),cost)
print("subthreshold cuts: (deleted, smaller side), count, minimum")
for key,n in sorted(cheap.items()):
    print(key,n,str(mins[key]))
```
