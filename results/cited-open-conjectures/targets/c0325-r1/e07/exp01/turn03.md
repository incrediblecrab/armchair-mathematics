```python
from math import comb
from functools import lru_cache as memo
from itertools import combinations
from collections import Counter
import numpy as np
import importlib.util, shutil, base64, zlib

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def hist(ws,t):
    if not ws:
        if not t: yield ()
        return
    w=ws[-1]
    for i in range(t//w+1):
        for v in hist(ws[:-1],t-i*w):
            yield v+(i,)

@memo(None)
def profiles(n,m):
    out=[]
    for p in hist(tuple(range(1,n+1)),n):
        rem=C(n,2)-sum(C(k,2)*p[k-1] for k in range(2,n+1))
        for q in hist(tuple(C(k,2) for k in range(2,n+1)),rem):
            if sum(q)>=m: out.append(p+(0,)+q)
    return out

@memo(None)
def degrees(P,m):
    n=len(P)//2
    groups=tuple(k for k,num in enumerate(P[:n],1) for _ in range(num))
    q=(0,)+P[n:]
    ks=tuple(k for k in range(3,n+1) if q[k])
    if any(k>len(groups) for k in ks): return ()
    for h in ks:
        targets={h*(n-h)-sum(g-1 for g in G) for G in combinations(groups,h)}
        bits=1
        for k in range(2,n+1):
            count=q[k]-(k==h)
            if not count: continue
            if h+k>n+1: return ()
            for _ in range(count):
                bits=bits<<(k-1) if h+k>n else bits | (bits<<(k-1))
        if not any(t>=0 and (bits>>t)&1 for t in targets): return ()
    target=tuple(k*q[k] for k in ks)
    opts={}
    for g in set(groups):
        others=list(groups); others.remove(g); others.sort(reverse=True)
        figs=[]
        def fig(j,left,v):
            if j<len(ks):
                k=ks[j]
                for i in range(min(q[k],left//(k-1))+1):
                    fig(j+1,left-i*(k-1),v+(i,))
                return
            d=left+sum(v)
            if d>m-2 or left>q[2] or any(d<k-1 and u<q[k] for k,u in zip(ks,v)): return
            if any(sum(others[:s])>left+sum(u*min(k-1,s) for k,u in zip(ks,v))
                   for s in range(1,len(others)+1)): return
            figs.append((v,left,d))
        fig(0,n-g,())
        choices=set()
        def group(i,start,w,twos,ds):
            if i==g:
                choices.add((w,tuple(sorted(ds)))); return
            for j in range(start,len(figs)):
                v,f,d=figs[j]
                t=tuple(x+y for x,y in zip(w,v))
                if twos+f<=q[2] and all(x<=q[k] for k,x in zip(ks,t)):
                    group(i+1,j,t,twos+f,ds+(d,))
        group(0,0,(0,)*len(ks),0,())
        if not choices: return ()
        opts[g]=choices
    order=sorted(groups,key=lambda g:len(opts[g]))
    bounds=[(0,)*len(ks)]
    for g in reversed(order):
        bounds.append(tuple(x+max(w[j] for w,_ in opts[g]) for j,x in enumerate(bounds[-1])))
    cur={((0,)*len(ks),())}
    for i,g in enumerate(order):
        nxt=set()
        for w,ds in cur:
            for v,es in opts[g]:
                t=tuple(x+y for x,y in zip(w,v))
                if all(x<=y<=x+z for x,y,z in zip(t,target,bounds[len(order)-1-i])):
                    nxt.add((t,tuple(sorted(ds+es))))
        cur=nxt
        if not cur: break
    return tuple(sorted({ds for _,ds in cur}))

@memo(None)
def pack(caps,large,twos):
    if sum(c for c,_ in caps)<sum(large)+2*twos or sum(t for _,t in caps)>len(large)+twos:
        return False
    if not large:
        return all(c>=2 or not t for c,t in caps) and twos<=sum(c//2 for c,_ in caps)
    k=large[0]
    for i,(c,t) in enumerate(caps):
        if c<k or (i and caps[i-1]==caps[i]): continue
        if pack(tuple(sorted(caps[:i]+caps[i+1:]+((c-k,False),))),large[1:],twos):
            return True
    return False

@memo(None)
def possible(dslist,m,Q):
    large=tuple(k for k in range(m,2,-1) for _ in range(Q[k-1]))
    return any(pack(tuple(sorted((m-d,True) for d in ds)),large,Q[1]) for ds in dslist)

@memo(None)
def draw(n,k,x):
    return [(i,C(k,i)*C(n-k,x-i)) for i in range(max(0,x+k-n),min(k,x)+1)]

@memo(None)
def line(a,b,x,y,k,l,z,h):
    def score(i):
        if i<2: return 0
        if not h: return 3-i
        return 4 if i==2 else 3 if i==3 else -4*max(0,i-4)
    return sum(u*v*score(i+j+z) for i,u in draw(a,k,x) for j,v in draw(b,l,y))

def data(A):
    n=A.shape[1]//2
    k=np.arange(1,n+1)
    return (A[:,n:]@k, ((A[:,:n]>0)*k).max(axis=1), ((A[:,n:]>0)*k).max(axis=1))

def contribution(A,n,m,x,y,z,h):
    o=line(n,m,x,y,1,1,0,h)
    w=([line(n,m,x,y,k,0,z,h) for k in range(1,n+1)] +
       [line(n,m,x,y,k,1,0,h)-k*o for k in range(1,n+1)])
    return A@np.array(w,dtype=np.int64)

def run(a,b):
    # Filter one-color profiles first, but retain their original deterministic indices.
    AP,BP=profiles(a,b),profiles(b,a)
    ai=[i for i,r in enumerate(AP) if degrees(r,b)]
    bi=[j for j,s in enumerate(BP) if degrees(s,a)]
    A=np.array([AP[i] for i in ai]); B=np.array([BP[j] for j in bi])
    print("type",a,b,"one-color figure profiles",len(ai),len(bi),flush=True)
    u,pa,qa=data(A); v,pb,qb=data(B)
    ok=(u[:,None]+v<=a*b)&((pa[:,None]>=2)|(pb>=2))
    if a==b: ok=np.triu(ok)
    I,J=np.nonzero(ok)
    for h in [0,1]:
        samples=sorted(((x,y,z) for x in range(a+1) for y in range(b+1) for z in range(2)
                        if x+y+z >= (5 if h else 3)),key=lambda s:sum(s),reverse=True)
        for x,y,z in samples:
            if not len(I): break
            cap=x+y+z-(3 if h else 1)
            ea=(np.minimum(pa,x)+z<=cap)&(np.minimum(qa,x)+min(y,1)<=cap)
            eb=(np.minimum(pb,y)+z<=cap)&(np.minimum(qb,y)+min(x,1)<=cap)
            E=ea[I]&eb[J]
            if not E.any(): continue
            want=(4*(x+y+z) if h else 3)*C(a,x)*C(b,y)-a*b*line(a,b,x,y,1,1,0,h)
            keep=~E|(contribution(A,a,b,x,y,z,h)[I]+contribution(B,b,a,y,x,z,h)[J]>=want)
            if not keep.all(): I,J=I[keep],J[keep]
        print("after figures and",("H" if h else "M"),len(I),flush=True)
    keep=[]
    for i,j in zip(I,J):
        ii,jj=ai[i],bi[j]
        r,s=AP[ii],BP[jj]
        if possible(degrees(r,b),b,s[b:]) and possible(degrees(s,a),a,r[a:]):
            keep.append((ii,jj))
    print("after owner capacities",len(keep),"distinct red/blue profiles",
          len({i for i,j in keep}),len({j for i,j in keep}),flush=True)
    raw=np.array(keep,dtype='<u2').reshape(-1,2).tobytes()
    enc=base64.b85encode(zlib.compress(raw,9)).decode()
    if len(enc)<=9500:
        print("portable pairs",a,b,enc,flush=True)
    else:
        for index in (0,1):
            ids=sorted({ij[index] for ij in keep})
            print("portable one-color ids",index,base64.b85encode(zlib.compress(np.array(ids,dtype='<u2').tobytes(),9)).decode())
    pack.cache_clear()

print("available",[(s,importlib.util.find_spec(s) is not None) for s in ('pynauty','igraph','rustworkx','rdkit','pysat')],
      [(s,shutil.which(s)) for s in ('dreadnaut','labelg','g++')],flush=True)
for a,b in [(7,11),(8,10),(9,9)]: run(a,b)
```
