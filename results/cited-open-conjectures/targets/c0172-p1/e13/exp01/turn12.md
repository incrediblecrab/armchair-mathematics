```python
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import time
import numpy as np
from pysat.solvers import Solver

tic=time.monotonic()
pc=np.array([i.bit_count() for i in range(16)],np.uint8)
def edge(a,b): return min(a,b),max(a,b)

@lru_cache(None)
def disks(k,t):
    if k==2: return ((),) if t==0 else ()
    out=[]
    for j in range(1,k-1):
        split=([(0,j)] if j>1 else [])+([(j,k-1)] if j<k-2 else [])
        for s in range(t+1):
            A=tuple(range(j+1))+tuple(range(k,k+s))
            B=tuple(range(j,k))+tuple(range(k+s,k+t))
            for a in disks(j+1,s):
                ea=[edge(A[x],A[y]) for x,y in a]
                for b in disks(k-j,t-s):
                    out.append(tuple(sorted(split+ea+[edge(B[x],B[y]) for x,y in b])))
    if t:
        for d in disks(k+1,t-1):
            if (0,k-1) not in d: out.append(tuple(sorted(d+((0,k),(k-1,k)))))
    return tuple(out)

@lru_cache(None)
def words(k):
    if k==1:return ((0,),)
    return tuple(w+(c,) for w in words(k-1) for c in range(min(4,max(w)+2)))

@lru_cache(None)
def levels(w):
    result=[]
    for i,c in enumerate(w):
        a=(1<<w[i-1])|(1<<w[(i+1)%len(w)])
        result.append((a,)+tuple(a|1<<j for j in range(4) if not a>>j&1 and a.bit_count()==1)+(15,))
    return tuple(result)

def signatures(k,t):
    ds=disks(k,t); e=4**t
    tail=(np.arange(e,dtype=np.int32)[None,:]>>(2*np.arange(t)[:,None]))&3
    inner=np.zeros((1<<t,e),np.uint8)
    for m in range(1,1<<t):
        b=m&-m; inner[m]=inner[m^b]|(1<<tail[b.bit_length()-1])
    a=np.zeros((len(ds),k+t),np.int32)
    chord=[]; hit=[]
    for ix,d in enumerate(ds):
        ch=h=0
        for i,j in d:
            if j<k:ch|=1<<(k*i+j)
            if i<k:h|=1<<i
            if j<k:h|=1<<j
        chord.append(ch);hit.append(h)
        for i,j in d+tuple((i-1 if i else k-1,i) for i in range(k)):
            a[ix,i]|=1<<j;a[ix,j]|=1<<i
    A=a&((1<<k)-1);B=a>>k
    block=max(1,min(128,100000//e))
    parts=[[] for d in ds]
    for w in words(k):
        bw=np.zeros(1<<k,np.uint8)
        for m in range(1,1<<k):
            b=m&-m;bw[m]=bw[m^b]|1<<w[b.bit_length()-1]
        lv=levels(w); sizes=tuple(map(len,lv)); D=int(np.prod(sizes))
        for st in range(0,len(ds),block):
            sl=slice(st,min(st+block,len(ds)));bc=bw[A[sl]];m=len(bc)
            ok=np.ones((m,e),bool)
            for i in range(k,k+t):ok&=pc[bc[:,i,None]|inner[B[sl,i]]]>=3
            code=np.zeros((m,e),np.int32);fac=1
            for i,L in enumerate(lv):
                look=np.array([L.index(15 if (s|L[0]).bit_count()>=3 else s|L[0]) for s in range(16)],np.int32)
                code+=fac*look[bc[:,i,None]|inner[B[sl,i]]];fac*=len(L)
            code[~ok]=D
            reach=np.zeros((m,D+1),bool);reach[np.arange(m)[:,None],code]=True
            grid=reach[:,:D].reshape((m,)+sizes[::-1])
            for i,L in enumerate(lv):
                q=np.moveaxis(grid,k-i,-1);q[...,:-1]|=q[...,-1:]
                if len(L)>2:q[...,0]|=np.any(q[...,1:-1],axis=-1)
            for j,row in enumerate(np.packbits(grid.reshape(m,D),axis=1,bitorder="little")):
                parts[st+j].append(int.from_bytes(row.tobytes(),"little"))
    return [(ch,h,tuple(p),t,d) for ch,h,p,d in zip(chord,hit,parts,ds)]

def dominates(r,s):
    return r[0]&s[0]==r[0] and r[1]&s[1]==s[1] and all(x&y==x for x,y in zip(r[2],s[2]))

front={}
for k,K in ((3,6),(4,5)):
    F=[]
    for t in range(K+1):
        rows=signatures(k,t)
        for r in rows:
            if not any(dominates(s,r) for s in F):
                F=[s for s in F if not dominates(r,s)]+[r]
        assert all(any(dominates(s,r) for s in F) for r in rows)
        print("rim",k,"interiors",t,"disks",len(rows),"frontier",len(F),flush=True)
    front[k]=F

outer=(0,1,7,3,5,7,8)
faces=((0,1,7,8),(2,5,4,6),(2,5,9),(2,6,9),(3,4,5),
       (3,4,10,7),(4,6,10),(5,7,6,9),(6,7,10))
n=11
base={edge(f[i-1],v) for f in faces+(outer,) for i,v in enumerate(f)}
oldnb=[tuple(b if a==v else a for a,b in base if v in (a,b)) for v in range(n)]
inc=[[(h,f.index(v)) for h,f in enumerate(faces) if v in f] for v in range(n)]
def chords(f,d):return frozenset(edge(f[a],f[b]) for a,b in d if b<len(f))

options=[[r for r in front[len(f)] if not chords(f,r[4])&base] for f in faces]
# A second selector problem asks for a still-uncovered tuple, NOT for a
# coloring. Its eventual UNSAT will certify all tuples, not a counterexample.
M=Solver(name="g3")
sels=[];z=0
for h,opts in enumerate(options):
    xs=list(range(z+1,z+len(opts)+1));z+=len(opts);sels.append(xs)
    M.add_clause(xs)
    for a,b in combinations(xs,2):M.add_clause([-a,-b])
    for i,r in enumerate(opts):
        cr=chords(faces[h],r[4])
        for j in range(h):
            for l,s in enumerate(options[j]):
                if cr&chords(faces[j],s[4]):M.add_clause([-xs[i],-sels[j][l]])

def solve_graph(pick):
    G=list(map(set,oldnb));tri=[]
    for f,opts,i in zip(faces,options,pick):
        _,_,_,t,d=opts[i];k=len(f);lab=f+tuple(range(len(G),len(G)+t))
        G.extend(set() for _ in range(t))
        for a,b in d:
            x,y=lab[a],lab[b]
            assert x!=y and y not in G[x]
            G[x].add(y);G[y].add(x)
        tri.extend((u,v) for u,v in zip(f,f[1:]+f[:1]))
    with Solver(name='m22') as S:
        X=lambda v,c:4*v+1+c
        for v,ns in enumerate(G):
            S.add_clause([X(v,c) for c in range(4)])
            for a,b in combinations(range(4),2):S.add_clause([-X(v,a),-X(v,b)])
            for forb in combinations(range(4),min(3,len(ns))-1):
                S.add_clause([X(u,c) for u in ns for c in range(4) if c not in forb])
        if not S.solve():return None,G
        # Prefer widely reusable core words, but do not require properness.
        ass=[];s=4*len(G)
        for a,b in sorted(set(map(lambda e:edge(*e),tri))):
            s+=1
            for c in range(4):S.add_clause([-s,-X(a,c),-X(b,c)])
            if S.solve(assumptions=ass+[s]):ass.append(s)
        for v,ns in enumerate(oldnb):
            if len(ns)<3:continue
            s+=1
            for forb in combinations(range(4),2):
                S.add_clause([-s]+[X(u,c) for u in ns for c in range(4) if c not in forb])
            if S.solve(assumptions=ass+[s]):ass.append(s)
        assert S.solve(assumptions=ass)
        mod=set(S.get_model())
        w=tuple(next(c for c in range(4) if X(v,c) in mod) for v in range(len(G)))
        assert all(len({w[u] for u in ns})>=min(3,len(ns)) for ns in G)
        return w[:n],G

@lru_cache(None)
def gridfilters(cw):
    L=levels(cw);D=int(np.prod(tuple(map(len,L))))
    ret=[]
    fac=1
    for ls in L:
        one=[sum(1<<i for i in range(D) if i//fac%len(ls)==j) for j in range(len(ls))]
        ret.append([sum(one[j] for j in range(len(ls)) if mask>>j&1) for mask in range(1<<len(ls))])
        fac*=len(ls)
    return ret,(1<<D)-1

@lru_cache(None)
def supported(h,cw,req,ban):
    filters,grid=gridfilters(cw)
    for i,q in enumerate(req):grid&=filters[i][q]
    ix=words(len(cw)).index(cw)
    return sum(1<<j for j,r in enumerate(options[h]) if not r[1]&ban and r[2][ix]&grid)

def boxes(w):
    cws=[]; lev=[];req=[]; bans=[0]*len(faces)
    for f in faces:
        colors=list(dict.fromkeys([w[v] for v in f]+list(range(4))))
        cw=tuple(colors.index(w[v]) for v in f);cws.append(cw)
        lv=tuple(tuple(sum(1<<colors[c] for c in range(4) if m>>c&1) for m in L) for L in levels(cw))
        lev.append(lv);req.append([(1<<len(L))-1 for L in lv])
    tasks=[]
    for v,ns in enumerate(oldnb):
        o=sum(1<<c for c in {w[u] for u in ns})
        if o.bit_count()>=3:continue
        ways=[]
        if o.bit_count()>=min(3,len(ns)):
            ways.append([(h,i,None) for h,i in inc[v]])
        for h,i in inc[v]:
            q=sum(1<<j for j,s in enumerate(lev[h][i]) if (s|o).bit_count()>=3)
            ways.append([(h,i,q)])
        if o.bit_count()==1:
            for (h,i),(b,l) in combinations(inc[v],2):
                for c,d in product(range(4),repeat=2):
                    if c==d or o&(1<<c|1<<d):continue
                    a=sum(1<<j for j,s in enumerate(lev[h][i]) if s>>c&1)
                    e=sum(1<<j for j,s in enumerate(lev[b][l]) if s>>d&1)
                    ways.append([(h,i,a),(b,l,e)])
        tasks.append(ways)
    full=[(1<<len(opts))-1 for opts in options]
    def walk(k,avail):
        if k==len(tasks):
            yield tuple(avail);return
        for way in tasks[k]:
            old=[];a=avail.copy()
            for h,i,q in way:
                old.append((h,i,req[h][i],bans[h]))
                if q is None:bans[h]|=1<<i
                else:req[h][i]&=q
                a[h]=supported(h,cws[h],tuple(req[h]),bans[h])
                if not a[h]:break
            else:
                yield from walk(k+1,a)
            for h,i,q,b in reversed(old):req[h][i]=q;bans[h]=b
    init=[supported(h,cw,tuple(q),0) for h,(cw,q) in enumerate(zip(cws,req))]
    if all(init):
        yield from walk(0,init)

nw=nr=0;worst=0;first=None
while M.solve():
    model=set(M.get_model());pick=tuple(next(j for j,v in enumerate(xs) if v in model) for xs in sels)
    w,G=solve_graph(pick)
    if w is None:
        print("ZERO unrestricted valid maps by one-hot UNSAT; outer",outer,"bounded core faces",faces,
              "per-face root-peeling extra edges",[opts[i][4] for opts,i in zip(options,pick)],flush=True)
        from itertools import product as assignments
        # Independent elimination count: enumerate the unrestricted core orbits,
        # then join the full per-face tables by the exhaustive star allocations.
        zero=all(not any(all(b>>i&1 for b,i in zip(B,pick)) for B in boxes(u)) for u in words(n))
        print("independent unrestricted count is zero:",zero,flush=True)
        raise SystemExit
    R=set(boxes(w))
    # These are exact star allocations: if two caps are individually too
    # weak, different third colors can still complete the shared star.
    assert any(all(b>>i&1 for b,i in zip(B,pick)) for B in R)
    keep=[]
    for B in sorted(R,key=lambda q:-sum(p.bit_count() for p in q)):
        if not any(all(a&b==a for a,b in zip(B,C)) for C in keep):
            keep.append(B)
    for B in keep:
        M.add_clause([x for xs,mask in zip(sels,B) for i,x in enumerate(xs) if not mask>>i&1])
    nw+=1;nr+=len(keep);worst=max(worst,len(keep))
    if first is None:first=(pick,w,len(keep))
    if time.monotonic()-tic>250:
        print("PARTIAL core words",nw,"rectangles",nr,"first",first,flush=True);raise SystemExit
M.delete()
def total(full):
    D={(0,frozenset()):1}
    for f,opts in zip(faces,options):
        k=len(f)
        specs=((t,d) for t in range((6 if k==3 else 5)+1) for d in disks(k,t)) if full else ((r[3],r[4]) for r in opts)
        by=Counter((t,chords(f,d)) for t,d in specs if not chords(f,d)&base)
        E=Counter()
        for (u,p),a in D.items():
            for (t,c),b in by.items():
                if not p&c:E[u+t,p|c]+=a*b
        D=E
    dist=Counter()
    for (t,c),a in D.items():dist[n+t]+=a
    return sum(dist.values()),min(dist),max(dist),dist[max(dist)]
print("ALL covered: 4 quadrilaterals <=5 interiors EACH and 5 triangles <=6 interiors EACH",
      "representatives (count,min n,max n,max-order count)",total(False),
      "actual legal filling tuples",total(True),"core words",nw,
      "maximal rectangles across words",nr,"most for one word",worst,
      "first tuple and witness core word",first,"elapsed",round(time.monotonic()-tic,2),flush=True)
```
