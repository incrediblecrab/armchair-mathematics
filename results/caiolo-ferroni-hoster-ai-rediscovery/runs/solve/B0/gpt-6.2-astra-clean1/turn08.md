```python
from itertools import permutations
from collections import Counter
from math import comb
import networkx as nx, sympy as sp, time
from functools import lru_cache
start=time.time()
atlas=nx.graph_atlas_g()
# Graphs indexing the frame arrangements with axes and all m gains on each edge.
# Store polynomials in q=m-1, and use counts of flats with a prescribed contraction.
graphs={}
lookup={}
for n in range(1,8):
    edges=[(i,j) for j in range(n) for i in range(j)]
    for ix,G in enumerate(atlas):
        if len(G)!=n:continue
        ee=list(G.edges()); adj=[0]*n
        for i,j in ee:adj[i]|=1<<j;adj[j]|=1<<i
        graphs[ix]=adj
        if n>6:continue
        for perm in permutations(range(n)):
            key=0
            for i,j in ee:
                a,b=perm[i],perm[j]
                if a>b:a,b=b,a
                key|=1<<(b*(b-1)//2+a)
            lookup[n,key]=ix
@lru_cache(None)
def parts(n):
    if n==0:return [((),0)]
    out=[];v=1<<(n-1)
    for blocks,s in parts(n-1):
        out.extend([(blocks,s),(blocks+(v,),s+1)])
        for k,b in enumerate(blocks):out.append((blocks[:k]+(b|v,)+blocks[k+1:],s+1))
    return out
def contractions(adj):
    n=len(adj); unions=[0]*(1<<n);conn=[False]*(1<<n)
    for b in range(1,1<<n):
        l=b&-b;unions[b]=unions[b^l]|adj[l.bit_length()-1]
        reach=l
        while 1:
            w=reach|unions[reach]&b
            if w==reach:break
            reach=w
        conn[b]=(reach==b)
    cnt=Counter()
    for blocks,s in parts(n):
        k=len(blocks)
        if k==0 or k==n or not all(conn[b] for b in blocks):continue
        key=0
        for j,b in enumerate(blocks):
            nei=unions[b];off=j*(j-1)//2
            for i in range(j):
                if nei&blocks[i]:key|=1<<(off+i)
        cnt[lookup[k,key],s-k]+=1
    return cnt
# Evaluate symbolically in q by interpolating integer gamma-vectors at m=1,...,n.
# The q-degrees of H_n are <=n-1 by contraction recurrence (each edge merge adds at most one).
def gamma(h):
    h=h.copy();g=[];d=len(h)-1
    for j in range(d//2+1):
        g.append(h[j])
        for i in range(d-2*j+1):h[i+j]-=g[-1]*comb(d-2*j,i)
    assert not any(h)
    return g
def add(a,b):
    return [(a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b)))]
def mul(a,b):
    y=[0]*(len(a)+len(b)-1)
    for i,v in enumerate(a):
        for j,w in enumerate(b):y[i+j]+=v*w
    return y
def prod(*args):
    a=[1]
    for b in args:a=mul(a,b)
    return a
def plus(*s):
    a=[0]
    for b in s:a=add(a,b)
    return a
def discr(g):
    a,b,c=g[:3]
    if len(g)==3:return plus(prod(b,b),prod([-4],a,c))
    d=g[3]
    return plus(prod([18],a,b,c,d),prod([-4],b,b,b,d),prod(b,b,c,c),prod([-4],a,c,c,c),prod([-27],a,a,d,d))
hs={}; stats=Counter();unproved=[]
for ix,adj in graphs.items():
    n=len(adj);cnt=contractions(adj);vals=[]
    for m in range(1,8):
        h=[(-1)**(n+1)]*n
        for (iy,p),v in cnt.items():
            f=hs[iy][m-1];d=n-len(f);a=(-1)**(d+1)*v*m**p
            for j,w in enumerate(f):
                for i in range(d+1):h[i+j]+=a*w
        vals.append(h)
    hs[ix]=vals
    if n<5:continue
    ys=list(zip(*(gamma(h) for h in vals[:n])))
    polys=[]
    for y in ys:
        from fractions import Fraction
        f=[0];basis=[1];y=list(y)
        for k in range(n):
            f=add(f,[z*y[0] for z in basis])
            y=[v-u for u,v in zip(y,y[1:])]
            basis=[Fraction(z,k+1) for z in mul(basis,[-k,1])]
        assert all(z==int(z) for z in f)
        polys.append(list(map(int,f)))
    D=discr(polys)
    if min(D)<0:
        q=sp.symbols('q')
        f=sp.Poly.from_list(D[::-1],q)
        if f.eval(0)<0 or f.count_roots(0,sp.oo):
            unproved.append((ix,n,D))
    else:stats[n]+=1
print('Coefficientwise nonnegative discriminants in m-1:',stats,'unproved:',unproved[:3],'seconds:',round(time.time()-start))
```
