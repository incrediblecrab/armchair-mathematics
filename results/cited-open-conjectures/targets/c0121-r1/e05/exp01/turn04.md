```python
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict
from math import gcd, lcm
import numpy as np
from sympy import Matrix

T=((0,2),(2,4),(4,7),(0,7),(2,7),(4,6),(7,9))
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def setup(m):
    arcs=[(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1]
    N=len(arcs)
    compat=[sum(1<<j for j in range(i+1,N) if not cross(a,arcs[j])) for i,a in enumerate(arcs)]
    pos=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==0)
    neg=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==1)
    def walk(s,can):
        if m%2 or bool(s&pos)==bool(s&neg): yield s
        while can:
            bit=can&-can; can-=bit
            yield from walk(s|bit,can&compat[bit.bit_length()-1])
    cells=np.array(list(walk(0,(1<<N)-1)),dtype=np.uint64)
    def splitvec(a,b):
        return np.array([int((c<=a<d)!=(c<=b<d)) for c,d in arcs],dtype=int)
    dist={a:splitvec(*a) for a in combinations(range(m),2)}
    return arcs,cells,dist

def prepare(T,arcs,dist):
    n=len(T); m=n+3; z=(0,)*n
    @cache
    def p(a,b):
        if (a,b) in T: return {tuple(int(t==(a,b)) for t in T):(1,0)}
        if b-a in (1,m-1): return {z:(1,0)}
        t=next(t for t in T if cross(t,(a,b))); c,d=t; h=T.index(t)
        ans={}
        for u,v in ((c,d),(d,c)):
            A=tuple(sorted((a,u))); B=tuple(sorted((b,v)))
            loss=dist[a,b]+dist[t]-dist[A]-dist[B]
            assert min(loss)>=0
            lose=sum(1<<int(i) for i in np.flatnonzero(loss))
            for x,(i,L) in p(*A).items():
                for y,(j,K) in p(*B).items():
                    s=tuple(x[k]+y[k]-(k==h) for k in range(n))
                    coef,mask=ans.get(s,(0,L|K|lose))
                    ans[s]=(coef+i*j,mask)
        return ans
    return {a:p(*a) for a in arcs if a not in T}

def screen(T,verbose=True):
    n=len(T); arcs,cells,dist=setup(n+3); P=prepare(T,arcs,dist)
    # A feasible planar split stratum S exposes a term iff none of that
    # term's losing splits is in S. Save a representative of every mask.
    frames=np.zeros(len(cells),dtype=np.uint64); ids={}; edgeinfo={}
    def direction(a,x,y):
        d=tuple(q-p for p,q in zip(x,y))
        if d not in ids: ids[d]=len(ids)
        h=ids[d]; assert h<64
        return h
    for a,p in P.items():
        terms=sorted(p); losses=np.asarray([p[x][1] for x in terms],dtype=np.uint64)
        hit=(cells[:,None]&losses)==0
        assert np.all(hit.any(axis=1))
        rows=np.flatnonzero(hit.sum(axis=1)==2)
        i,k=np.nonzero(hit[rows])[1].reshape(-1,2).T
        pair=i*len(terms)+k
        for code in np.unique(pair):
            h,t=divmod(int(code),len(terms)); x,y=terms[h],terms[t]
            idx=direction(a,x,y); edgeinfo[a,x,y]=idx
            frames[rows[pair==code]] |= np.uint64(1<<idx)
    masks,rep=np.unique(frames,return_index=True)
    rep={int(k):int(cells[i]) for k,i in zip(masks,rep)}
    maximal=[]
    for f in sorted(rep,key=int.bit_count,reverse=True):
        if not any((f&M)==f for M in maximal): maximal.append(f)
    ds=list(ids); js=[j for j,(a,b) in enumerate(T) if (n+3)%2 or (a-b)%2]
    print("A",n,"feasible split strata",len(cells),"distinct exposed edges",len(edgeinfo),
          "directions",len(ds),"frames",len(rep),"maximal frames by size",
          sorted(Counter(f.bit_count() for f in maximal).items()),flush=True)
    # Each independent subset of a maximal frame extends to a basis of
    # that frame. Test all such bases; zero coordinates discard extraneous columns.
    seen=set(); ranks=Counter(); hist=Counter(); bad=set()
    for f in maximal:
        I=[i for i in range(len(ds)) if f>>i&1]
        r=Matrix([ds[i] for i in I]).rank(); ranks[len(I),r]+=1
        for B in combinations(I,r):
            if B in seen: continue
            seen.add(B)
            A=Matrix([ds[i] for i in B]).T
            rows=A.T.rref()[1]
            if len(rows)!=r: continue
            R=A[list(rows),:].inv()
            for j in js:
                if j not in rows: continue
                v=R[:,rows.index(j)]
                if any(c!=int(t==j) for t,c in enumerate(A*v)): continue
                g=lcm(*(int(x.q) for x in v)); hist[g]+=1
                if g>1:
                    bad.add((j,tuple((i,int(g*x)) for i,x in zip(B,v) if x),g))
    print("maximal frame (size,rank) counts",sorted(ranks.items()),"basis-axis step histogram",sorted(hist.items()),
          "distinct nonunit circuits before requiring arc compatibility",len(bad),flush=True)
    if bad: print("first candidates",sorted(bad)[:8])
    return bad
screen(T)
```
