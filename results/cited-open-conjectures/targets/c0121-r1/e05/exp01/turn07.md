```python
from itertools import combinations
from functools import cache
from collections import Counter
from math import lcm
import numpy as np
from sympy import Matrix

def indices(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def cross(x,y):
    a,b=x; c,d=y
    return a<c<b<d or c<a<d<b

def lattice(cols,n):
    M=list(map(list,zip(*cols))); h=0; index=1
    for j in range(len(cols)):
        k=next((i for i in range(h,n) if M[i][j]),None)
        if k is None: continue
        M[k],M[h]=M[h],M[k]
        for i in range(h+1,n):
            while M[i][j]:
                q=M[i][j]//M[h][j]
                M[i]=[x-q*y for x,y in zip(M[i],M[h])]
                if M[i][j]: M[i],M[h]=M[h],M[i]
        index*=abs(M[h][j]); h+=1
        if h==n: break
    return h,index

def run(m,start):
    n=m-3
    arcs=[(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1]
    ai={a:i for i,a in enumerate(arcs)}; N=len(arcs)
    compat=[sum(1<<j for j in range(i+1,N) if not cross(a,arcs[j])) for i,a in enumerate(arcs)]
    pos=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==0)
    neg=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==1)
    def walk(s,can):
        yield s
        while can:
            b=can&-can; can-=b
            yield from walk(s|b,can&compat[b.bit_length()-1])
    cells=[]; tris=[]
    for s in walk(0,(1<<N)-1):
        if s.bit_count()==n: tris.append(s)
        if m%2 or bool(s&pos)==bool(s&neg): cells.append(s)
    cells=np.array(cells,dtype=np.uint64)
    if n==7:
        reps=[((0,2),(2,4),(4,7),(0,7),(2,7),(4,6),(7,9))]
    else:
        maps=[[ai[tuple(sorted(((off+sg*a)%m,(off+sg*b)%m)))] for a,b in arcs]
              for off in range(m) for sg in (-1,1)]
        triangles=[sum(1<<ai[e] for e in ((a,b),(b,c),(a,c)))
                   for a,b,c in combinations(range(m),3)
                   if all(e in ai for e in ((a,b),(b,c),(a,c)))]
        seen=set(); reps=[]
        for s in sorted(tris):
            if s in seen: continue
            ids=tuple(indices(s))
            seen.update(sum(1<<mp[i] for i in ids) for mp in maps)
            inner=[t for t in triangles if t&s==t]
            if any(t&u for t,u in combinations(inner,2)): reps.append(tuple(arcs[i] for i in ids))
        assert len(reps)==208 and start==199
    dist={(a,b):np.array([int((c<=a<d)!=(c<=b<d)) for c,d in arcs],dtype=np.int8)
          for a,b in combinations(range(m),2)}
    @cache
    def loss(a,t,A,B):
        v=dist[a]+dist[t]-dist[A]-dist[B]
        assert min(v)>=0
        return sum(1<<int(i) for i in np.flatnonzero(v))
    sums=[0]*5; hist=Counter()
    for idx,T in enumerate(reps[start:],start+1):
        @cache
        def p(a,b):
            if (a,b) in T: return {tuple(int(e==(a,b)) for e in T):(1,0)}
            if b-a in (1,m-1): return {(0,)*n:(1,0)}
            t=next(t for t in T if cross(t,(a,b))); u,v=t; j=T.index(t)
            out={}
            for c,d in ((u,v),(v,u)):
                A=tuple(sorted((a,c))); B=tuple(sorted((b,d))); lose=loss((a,b),t,A,B)
                for x,(cx,lx) in p(*A).items():
                    for y,(cy,ly) in p(*B).items():
                        e=tuple(x[k]+y[k]-(k==j) for k in range(n)); L=lose|lx|ly
                        old,L0=out.get(e,(0,L))
                        if L!=L0:
                            assert np.array_equal((cells&np.uint64(L))==0,(cells&np.uint64(L0))==0)
                        out[e]=(old+cx*cy,L0)
            return out
        ds=[]; di={}; frames=np.zeros(len(cells),dtype=np.uint64); edges=0
        for arc in arcs:
            if arc in T: continue
            P=p(*arc); S=sorted(P)
            hit=(cells[:,None]&np.array([P[x][1] for x in S],dtype=np.uint64))==0
            cnt=hit.sum(axis=1); assert np.all(cnt>0)
            rows=np.flatnonzero(cnt==2)
            uv=np.nonzero(hit[rows])[1].reshape(-1,2)
            codes=uv[:,0]*len(S)+uv[:,1]
            for z in np.unique(codes):
                a,b=divmod(int(z),len(S)); d=tuple(y-x for x,y in zip(S[a],S[b]))
                if d not in di: di[d]=len(ds); ds.append(d)
                assert di[d]<64
                frames[rows[codes==z]] |= np.uint64(1<<di[d]); edges+=1
        masks=sorted(map(int,np.unique(frames)),key=int.bit_count,reverse=True)
        maximal=[]
        for f in masks:
            if not any(f&M==f for M in maximal): maximal.append(f)
        visited=set(); count=bad=0; local=Counter()
        for f in maximal:
            ids=tuple(indices(f)); r,_=lattice([ds[k] for k in ids],n)
            for B in combinations(ids,r):
                if B in visited: continue
                visited.add(B); cols=[ds[k] for k in B]
                h,index=lattice(cols,n)
                if h!=r: continue
                local[index]+=1; count+=1
                if index!=1:
                    A=Matrix(cols).T; pivot=list(A.T.rref()[1]); V=A[pivot,:].inv()
                    for k,j in enumerate(pivot):
                        v=V[:,k]
                        if all(c==(i==j)*1 for i,c in enumerate(A*v)):
                            g=lcm(*(int(x.q) for x in v))
                            if g>=2:
                                bad+=1
                                print("nonunit",idx,T,j,g,[(d,int(g*x)) for d,x in zip(cols,v) if x],flush=True)
        hist.update(local); p.cache_clear()
        stats=(edges,len(masks),len(maximal),count,bad)
        sums=[x+y for x,y in zip(sums,stats)]
        print("rank,orbit,edges,frames,maximal,bases,nonunit-axis-hits",n,idx,*stats,flush=True)
    print("rank, cells per seed, batch totals, indices",n,len(cells),sums,sorted(hist.items()))
    if n==9:
        prefix=[100769,2805724,354236,506627,0]
        print("A9 all 208 totals", [a+b for a,b in zip(prefix,sums)])

run(10,0)
run(12,199)
```
