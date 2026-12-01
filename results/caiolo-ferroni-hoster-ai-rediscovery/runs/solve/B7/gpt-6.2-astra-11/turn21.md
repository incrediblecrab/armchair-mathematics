```python
from math import comb
from itertools import combinations
import numpy as np
from random import Random
# Bicircular matroids on a multigraph with a loop at each vertex. A flat
# consists of all edges internal to a zero block Z and a forest outside Z.
# Its restriction is the bicircular matroid on Z plus one coloop per
# forest edge. Compute batches of flag numbers for these product types.
def scan(n,batches,B):
    rng=np.random.default_rng(814+n);py=Random(81+n)
    N=1<<n;edges=list(combinations(range(n),2));rank=np.array([i.bit_count() for i in range(N)])
    L={}
    for k in range(5,n+1):
        m=1<<(k-1); l=np.zeros(((k-1)//2+1,m),int)
        for t in range(m//2):
            if t&t<<1:continue
            u=m-1-t;s=u
            while True:
                l[t.bit_count(),s]+=(-1)**((u^s).bit_count())
                if not s:break
                s=(s-1)&u
        L[k]=l
    def engine(w,ex=False):
        B=w.shape[1];one=np.ones(B,dtype=object if ex else np.longdouble)
        # Weighted spanning trees of each induced vertex subset (split
        # at the first edge incident to the component of a second root).
        trees={1<<i:one for i in range(n)}
        for p in range(1,N):
            if rank[p]<2:continue
            a=p&-p;b=(p-a)&(a-p)
            # Unique edge incident to a on the path from a to b.
            v=p^a^b;s=v;val=0
            while True:
                c=a|s;d=p^c
                val=val+trees[c]*trees[d]*sum(w[i] for i,(l,r) in enumerate(edges)
                                              if (a==(1<<l) and d>>r&1) or (a==(1<<r) and d>>l&1))
                if not s:break
                s=(s-1)&v
            trees[p]=val
        forest={0:[one]}
        for p in range(1,N):
            a=p&-p;v=p-a;s=v;f=[0]*rank[p]
            while True:
                c=a|s;d=p^c
                for j,u in enumerate(forest[d]):
                    f[j+rank[c]-1]=f[j+rank[c]-1]+trees[c]*u
                if not s:break
                s=(s-1)&v
            forest[p]=f
        # A rank-selected flag ends at a flat on Z, with j old coloops
        # and a forest on p-Z. Track only rank masks needed up to n-1.
        A={}
        for p in range(N):
            for t in range(n-rank[p]+1):
                r=rank[p]+t
                F=np.zeros((1<<max(0,r-1),B),dtype=one.dtype);F[0]=one
                z=p
                while True:
                    for s,c in enumerate(forest[p^z]):
                        for j in range(t+1):
                            v=rank[z]+s+j
                            if not v or v==r:continue
                            f=A[z,s+j];u=1<<(v-1)
                            F[u:2*u]+=f*(c*comb(t,j))
                    if not z:break
                    z=(z-1)&p
                A[p,t]=F
        return A[N-1,0]
    best=(1,);cnt=0
    for _ in range(batches):
        w=np.exp2(rng.integers(0,55,size=(len(edges),B)).astype(np.longdouble))
        w*=rng.random(w.shape)>py.random()*.8
        arr=engine(w)
        for k,l in L.items():
            G=l@arr[:1<<(k-1)];cnt+=B
            if len(G)==3:
                v=1-4*(G[0]/G[1])*(G[2]/G[1])
            else:
                v=[]
                for g in G.T:
                    z=sorted(np.roots(np.array(g[::-1]/g[0],float)),key=abs)
                    v.append(-1 if any(abs(a.imag)>abs(a)*1e-5 for a in z) else min(abs((a-b)/(a+b)) for a,b in zip(z,z[1:])))
            t=np.argmin(v)
            if v[t]<0:
                e=np.array([[int(a)] for a in w[:,t]],dtype=object)
                g=(l@engine(e,True)[:1<<(k-1)])[:,0].tolist()
                import sympy as sp
                p=sp.Poly.from_list(g[::-1],sp.Symbol('t')).sqf_part()
                if p.count_roots(-sp.oo,0)!=p.degree():
                    print("FOUND bicircular",n,edges,e.tolist(),k,g,flush=True);raise SystemExit
            if v[t]<best[0]:best=(float(v[t]),k)
    print("bicircular",n,cnt,best,flush=True)
scan(5,140,96);scan(6,70,96);scan(7,15,64)
```

