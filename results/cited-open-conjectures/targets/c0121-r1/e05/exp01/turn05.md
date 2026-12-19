```python
from itertools import combinations
from functools import cache
from collections import Counter, defaultdict
from math import lcm, prod
from time import monotonic
import numpy as np
from sympy import Matrix

m=11
n=m-3
arcs=[(a,b) for a,b in combinations(range(m),2) if 1<b-a<m-1]
N=len(arcs)
ai={a:i for i,a in enumerate(arcs)}
def cross(x,y):
    a,b=x;c,d=y
    return a<c<b<d or c<a<d<b
def indices(mask):
    while mask:
        b=mask&-mask; yield b.bit_length()-1; mask-=b
compat=[sum(1<<j for j in range(i+1,N) if not cross(a,arcs[j])) for i,a in enumerate(arcs)]
def walk(s,can):
    yield s
    while can:
        b=can&-can;can-=b
        yield from walk(s|b,can&compat[b.bit_length()-1])
allcells=list(walk(0,(1<<N)-1))
maps=[[ai[tuple(sorted(((off+sg*a)%m,(off+sg*b)%m)))] for a,b in arcs]
      for off in range(m) for sg in (-1,1)]
def adjacent(T):
    T=set(T)
    edges=list(combinations(range(m),3))
    hit=Counter(e for a,b,c in edges if {(a,b),(b,c),(a,c)}<=T for e in ((a,b),(b,c),(a,c)))
    return max(hit.values(),default=0)>=2
seen=set(); reps=[]
for s in sorted(x for x in allcells if x.bit_count()==n):
    if s in seen: continue
    ids=tuple(indices(s))
    seen.update(sum(1<<mp[i] for i in ids) for mp in maps)
    T=tuple(arcs[i] for i in ids)
    if adjacent(T): reps.append(T)
pos=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==0)
neg=sum(1<<i for i,(a,b) in enumerate(arcs) if a%2==b%2==1)
cells=np.array([s for s in allcells if m%2 or bool(s&pos)==bool(s&neg)],dtype=np.uint64)
dist={(a,b):np.array([int((c<=a<d)!=(c<=b<d)) for c,d in arcs],dtype=np.int8)
      for a,b in combinations(range(m),2)}
print("rank, eligible seed orbits, feasible split strata",n,len(reps),len(cells),flush=True)

def herm(cols):
    # Unimodular row operations. For independent columns, the product
    # of the pivots is the index in their saturated lattice.
    M=list(map(list,zip(*cols))); h=0; index=1
    for j in range(len(cols)):
        k=next((k for k in range(h,n) if M[k][j]),None)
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

def scan(T):
    @cache
    def p(a,b):
        if (a,b) in T: return {tuple(int(t==(a,b)) for t in T):(1,0)}
        if b-a in (1,m-1): return {(0,)*n:(1,0)}
        t=next(t for t in T if cross(t,(a,b))); c,d=t; j=T.index(t)
        out={}
        for u,v in ((c,d),(d,c)):
            A=tuple(sorted((a,u))); B=tuple(sorted((b,v)))
            diff=dist[a,b]+dist[t]-dist[A]-dist[B]
            assert min(diff)>=0
            lose=sum(1<<int(i) for i in np.flatnonzero(diff))
            for x,(cx,lx) in p(*A).items():
                for y,(cy,ly) in p(*B).items():
                    s=tuple(x[i]+y[i]-(i==j) for i in range(n))
                    mask=lose|lx|ly
                    c0,m0=out.get(s,(0,mask))
                    if m0!=mask:
                        assert np.array_equal((cells&np.uint64(mask))==0,(cells&np.uint64(m0))==0)
                    out[s]=(c0+cx*cy,m0)
        return out
    ds=[]; dindex={}; frames=np.zeros(len(cells),dtype=np.uint64)
    for a in arcs:
        if a in T: continue
        P=p(*a); S=sorted(P)
        hits=(cells[:,None]&np.asarray([P[x][1] for x in S],dtype=np.uint64))==0
        count=hits.sum(axis=1)
        assert np.all(count>0)
        rows=np.flatnonzero(count==2)
        u,v=np.nonzero(hits[rows])[1].reshape(-1,2).T
        code=u*len(S)+v
        for z in np.unique(code):
            x,y=divmod(int(z),len(S)); d=tuple(b-a for a,b in zip(S[x],S[y]))
            if d not in dindex: dindex[d]=len(ds); ds.append(d)
            h=dindex[d]; assert h<64
            frames[rows[code==z]] |= np.uint64(1<<h)
    masks=sorted(map(int,np.unique(frames)),key=int.bit_count,reverse=True)
    maximal=[]
    for f in masks:
        if not any((f&M)==f for M in maximal): maximal.append(f)
    done=set(); hist=Counter(); bad=set()
    for f in maximal:
        ids=tuple(indices(f)); r,_=herm([ds[i] for i in ids])
        for B in combinations(ids,r):
            if B in done: continue
            done.add(B)
            cols=[ds[i] for i in B]; h,index=herm(cols)
            if h!=r: continue
            hist[index]+=1
            if index==1: continue
            A=Matrix(cols).T; rows=list(A.T.rref()[1]); inv=A[rows,:].inv()
            for k,j in enumerate(rows):
                if not m%2 and sum(T[j])%2==0: continue
                v=inv[:,k]
                if not all(c==int(i==j) for i,c in enumerate(A*v)): continue
                g=lcm(*(int(x.q) for x in v))
                if g>1: bad.add((j,tuple((b,int(g*x)) for b,x in zip(B,v) if x),g))
    totals=(len(masks),len(maximal),sum(hist.values()),len(bad))
    for j,C,g in sorted(bad):
        mask=np.uint64(sum(1<<i for i,_ in C))
        for si in np.flatnonzero((frames&mask)==mask):
            s=int(cells[si]); opts=defaultdict(list)
            for a in arcs:
                if a in T: continue
                P=p(*a); H=sorted(x for x,(_,lost) in P.items() if not lost&s)
                if len(H)==2:
                    x,y=H; d=tuple(v-u for u,v in zip(x,y))
                    opts[dindex[d]].append((a,x,y))
            def assign(t,L):
                if t==len(C): return L
                for a,x,y in opts[C[t][0]]:
                    if any(a==b or cross(a,b) for b,_,_ in L): continue
                    Z=assign(t+1,L+[(a,x,y)])
                    if Z is not None: return Z
            Z=assign(0,[])
            if Z is None: continue
            length=[(s>>i&1)*((s&neg).bit_count() if not m%2 and pos>>i&1 else
                                 (s&pos).bit_count() if not m%2 and neg>>i&1 else 1) for i in range(N)]
            def raw(a,b): return sum(int(x)*y for x,y in zip(dist[tuple(sorted((a,b)))],length))
            beta=[raw(i,(i+1)%m) for i in range(m)]
            v=0
            for b in beta: v=-b-v
            pot=[v if m%2 else 0]
            for b in beta: pot.append(-2*b-pot[-1])
            assert pot[0]==pot[-1]
            w=tuple(2*raw(a,b)+pot[a]+pot[b] for a,b in T)
            assert w[j]==0
            for a,x,y in Z:
                P=p(*a); score=lambda z:sum(b*t for b,t in zip(w,z))
                assert {z for z in P if score(z)==max(map(score,P))}=={x,y}
            endpoints=[]
            for sg in (-1,1):
                X=[z[1+(sg*c>0)] for z,(_,c) in zip(Z,C)]
                alpha=tuple(sum(abs(c)*x[t] for x,(_,c) in zip(X,C)) for t in range(n))
                coef=prod(p(*z[0])[x][0]**abs(c) for x,z,(_,c) in zip(X,Z,C))
                endpoints.append((alpha,coef))
            assert all(endpoints[1][0][t]-endpoints[0][0][t]==g*(t==j) for t in range(n))
            print("WITNESS T,j,g,weight,arcs/endpoints/signed powers,exact endpoint terms:",
                  T,j,g,w,list(zip(Z,[c for _,c in C])),endpoints,flush=True)
            return totals,hist,True
    p.cache_clear()
    return totals,hist,False

start=monotonic(); sums=[0]*4; allhist=Counter()
for i,T in enumerate(reps):
    totals,hist,found=scan(T)
    sums=[a+b for a,b in zip(sums,totals)]; allhist.update(hist)
    if i==0 or (i+1)%10==0 or i+1==len(reps) or found or monotonic()-start>242:
        print("completed",i+1,"aggregate frames/maximal/bases/nonunit-axis-circuits",sums,
              "basis saturation indices",sorted(allhist.items()),"seconds",round(monotonic()-start,1),flush=True)
    if found or monotonic()-start>242: break
```
