```python
import os, tempfile, time
from itertools import combinations, product
from functools import lru_cache
from collections import Counter

source = r'''
from itertools import combinations, product
from functools import lru_cache
from collections import Counter
import numpy as np

def setup(sizes):
    global B,g,E,ei,cap,inc,ends,X,Y,F,types,db,maps
    B = []
    for n in sizes:
        lo = sum(map(len,B))
        B.append(tuple(range(lo,lo+n)))
    g = [i for i,b in enumerate(B) for _ in b]
    E = [(u,v) for v in range(24) for u in range(v) if (g[u]^g[v]) != 1]
    ei = {e:i for i,e in enumerate(E)}
    cap = [9-len(B[g[v]^1]) for v in range(24)]
    inc = [sum(1<<j for j,e in enumerate(E) if v in e) for v in range(24)]
    ends = [(1<<u)|(1<<v) for u,v in E]
    X,Y = 4095,4095<<12
    a = np.fromiter((i.bit_count() for i in range(4096)),np.uint8)
    F = np.flatnonzero((a[:,None]+a[None,:]==12).ravel()).astype(np.int32)
    F = F[(F!=X)&(F!=Y)]
    assert len(F)==2704154
    profiles.cache_clear()
    star.cache_clear()
    types,db,maps = {},{},{}
    flipok = sizes[:2]==sizes[2:]
    for k,(u,v) in enumerate(E):
        opt = min((g[x]^f,g[y]^f,f,x,y) for x,y in [(u,v),(v,u)]
                  for f in ([0,2] if flipok else [0]))
        i,j,f,x,y = opt
        key = (i,j)
        if key not in types:
            types[key]=(B[i][0],B[j][int(i==j)])
        sx,sy = types[key]
        perm = [-1]*24
        perm[sx],perm[sy] = x,y
        for h in range(4):
            rem = iter(z for z in B[h^f] if z not in (x,y))
            for z in B[h]:
                if perm[z]<0: perm[z]=next(rem)
        fw = [ei[tuple(sorted((perm[a],perm[b])))] for a,b in E]
        inv = [0]*len(E)
        for l,h in enumerate(fw): inv[h]=l
        maps[k]=key,fw,inv

def inds(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

@lru_cache(None)
def profiles(i,j):
    ans=[]
    for t in range(6):
        for N in product(*(range(len(b)+1) for b in B)):
            if sum(N)!=12-t or N[i]<1+(i==j) or not N[j]: continue
            rows=[[],[],[]]
            for a in product(*(range(n+1) for n in N)):
                s=sum(a)
                if not s%2 or s>11-2*t: continue
                q=[12-t-s-N[h^1]+a[h^1]-cap[B[h][0]] for h in range(4)]
                over=[h for h in range(4) if a[h] and q[h]>0]
                special=over[0] if len(over)==1 and a[over[0]]==q[over[0]]==1 else -1
                if not over: rows[2].append(a)
                if a[i] and (not over or special==i): rows[0].append(a)
                if a[j] and (not over or special==j): rows[1].append(a)
            def finish(out,rem,n,lo):
                if not n:
                    if not any(rem): ans.append((t,tuple(out)))
                    return
                for l in range(lo,len(rows[2])):
                    a=rows[2][l]
                    b=tuple(x-y for x,y in zip(rem,a))
                    if min(b)>=0: finish(out+[a],b,n-1,l)
            for a in rows[0]:
                for b in rows[1]:
                    rem=tuple(x-y-z for x,y,z in zip(N,a,b))
                    if min(rem)>=0: finish([a,b],rem,t,0)
    return ans

@lru_cache(120000)
def star(u,V):
    return sum(1<<ei[e] for v in inds(V) if (e:=tuple(sorted((u,v)))) in ei)

def reqmask(rows):
    seen=out=0
    for C in rows:
        for u in inds(C): out |= star(u,seen)
        seen |= C
    return out

def group_alloc(free,ks):
    if not ks:
        yield ()
        return
    for c in combinations(free,ks[0]):
        m=sum(1<<x for x in c)
        for tail in group_alloc(tuple(x for x in free if not ((m>>x)&1)),ks[1:]):
            yield (m,)+tail

def embeddings(i,j,rows,first=False):
    x,y=types[i,j]
    edge=1<<ei[tuple(sorted((x,y)))]
    by=[]
    for h in range(4):
        ks=[a[h]-int(l==0 and h==i)-int(l==1 and h==j) for l,a in enumerate(rows)]
        opts=group_alloc(tuple(v for v in B[h] if v not in (x,y)),ks)
        by.append([next(opts)] if first else list(opts))
    for alloc in product(*by):
        shores=[sum(q) for q in zip(*alloc)]
        shores[0]|=1<<x
        shores[1]|=1<<y
        if not first and any(rows[l]==rows[l-1] and shores[l]<=shores[l-1]
                             for l in range(3,len(rows))): continue
        yield reqmask(shores)&~edge

def build(key):
    i,j=key
    T=sorted({m for _,rows in profiles(i,j) for m in embeddings(i,j,rows)})
    L=len(T)
    allT=(1<<L)-1
    cuts=[0]*len(E)
    deg=[[0]*(cap[v]+1) for v in range(24)]
    for n,m in enumerate(T):
        b=1<<n
        for h in inds(m): cuts[h]|=b
        for v in range(24):
            d=(m&inc[v]).bit_count()
            assert d<=cap[v]
            for q in range(1,d+1): deg[v][q]|=b
    db[key]=T,allT,cuts,deg

def query(e,R,K):
    # Return precisely the templates compatible with all deletions, degree caps and keeps.
    key,fw,inv=maps[e]
    T,ok,cuts,deg=db[key]
    rs=[inv[k] for k in inds(R)]
    for k in inds(K): ok &= ~cuts[inv[k]]
    local=[[] for _ in range(24)]
    for h in rs:
        for v in E[h]: local[v].append(h)
    for v,I in enumerate(local):
        m=len(I)
        if not m: continue
        a=[ok]+[0]*m
        for n,h in enumerate(I):
            for l in range(n+1,0,-1): a[l] |= a[l-1]&cuts[h]
        for l in range(1,m+1):
            ok &= ~(deg[v][cap[v]-m+l]&~a[l])
        if not ok: break
    return ok

def realmask(e,n):
    key,fw,_=maps[e]
    return sum(1<<fw[k] for k in inds(db[key][0][n]))

def mixedcheck(R):
    p=np.zeros(1<<24,dtype=np.uint16)
    p[0]=1
    for h,(u,v) in enumerate(E):
        if R>>h&1: continue
        w,z=1<<u,1<<v
        p[z:2*z].reshape(-1,2,w)[:,1,:]+=p[:z].reshape(-1,2,w)[:,0,:]
    assert p[X]==p[Y]==0
    q=p[F]
    return int(np.count_nonzero(q==0)),int(q.min())

def mandatory(R,K):
    H=K
    for v in range(24):
        d=(R&inc[v]).bit_count()
        assert d<=cap[v]
        if d==cap[v]: H |= inc[v]&~R
    return H

def rank_edges(R,K):
    H=mandatory(R,K)
    out=[]
    for e in inds(H):
        opts=query(e,R,K)
        # Discard requirements already satisfied by an implanted template.
        key,_,inv=maps[e]
        rr=sum(1<<inv[k] for k in inds(R))
        if any(not(db[key][0][n]&~rr) for n in inds(opts)): continue
        out.append((opts.bit_count(),e,opts))
    return sorted(out)
'''
with tempfile.NamedTemporaryFile(mode='w',prefix='ly24_search_',suffix='.py',delete=False) as f:
    f.write(source)
    print("helper",f.name,flush=True)
exec(source)
tic=time.monotonic()
setup((5,7,5,7))
for key in types:
    build(key)
    print("template database",key,len(db[key][0]),flush=True)
key=(0,2)
u,v=types[key]
e=ei[u,v]
K=1<<e
for i,(t,rows) in enumerate(profiles(*key)):
    R=next(embeddings(*key,rows,first=True))
    bad,minimum=mixedcheck(R)
    rank=rank_edges(R,K)
    print("root",i,"shores",rows,"missing",R.bit_count(),"bad",bad,"minP",minimum,
          "mandatory",mandatory(R,K).bit_count(),"tightest",
          [(E[h],n) for n,h,_ in rank[:8]],flush=True)
    if bad or not rank or rank[0][0]>500: continue
    n,h,opts=rank[0]
    K2=K|1<<h
    counts=Counter()
    for b in inds(opts):
        R2=R|realmask(h,b)
        assert not(R2&K2) and all((R2&I).bit_count()<=c for I,c in zip(inc,cap))
        # Stop as soon as one forced-present edge has no possible certificate.
        for z in inds(mandatory(R2,K2)):
            if not query(z,R2,K2):
                counts['impossible edge']+=1
                break
        else:
            counts['not eliminated']+=1
    print("second level",i,"edge",E[h],"branches",n,"results",dict(counts),flush=True)
print("seconds",round(time.monotonic()-tic,2))
```
