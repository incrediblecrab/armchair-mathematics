```python
from itertools import permutations
from collections import Counter
from functools import lru_cache
import numpy as np

@lru_cache(None)
def space(r):
    w=3**np.arange(r)
    g=(np.arange(3**r)[:,None]//w%3).astype(np.int16)
    neg=((-g%3)@w).astype(np.int16)
    add=np.stack([((g+v)%3)@w for v in g]).astype(np.int16)
    return w,g,neg,add

marks=[[0,1,3,9,0,1,3,9,13],[0,1,3,9,0,1,3,10,12],
       [0,1,3,9,0,1,4,10,14],[0,1,3,9,4,10,14,17,23]]
w,g,neg,add=space(3)
autos=[]
for A in marks:
    sites=set(A); fs=[]
    for o in sites:
        for B in permutations(sites-{o},3):
            M=(g[list(B)]-g[o])%3
            f=((g@M+g[o])%3)@w
            if sorted(f[A])==sorted(A):
                fs.append((f,((g@M)%3)@w))
    autos.append(fs)

def models(t,ext):
    charts=[]; lookup={}; reverse=[]
    for tag,A in enumerate(marks):
        for o in ([0] if ext else range(27)):
            for e in (range(1,27) if t else [0]):
                if (tag,o,e) in lookup: continue
                i=len(charts)
                for f,m in autos[tag]:
                    lookup[tag,0 if ext else int(f[o]),int(m[e])]=i
                basis=[e] if t else []
                for z in [1,3,9]:
                    cand=basis+[z]; k=len(cand)
                    if k<=3 and len(set(((space(k)[1]@g[cand]%3)@w).tolist()))==3**k:
                        basis.append(z)
                inv=np.empty(27,int); inv[(g@g[basis]%3)@w]=np.arange(27)
                charts.append((tag,o,e,inv[add[neg[o],A]]))
    for tag,o,e,V in charts: reverse.append(lookup[tag,o,int(neg[e])])
    b=6-t+ext
    seen=set()
    for i,(_,_,_,A) in enumerate(charts):
        for j in range(i,len(charts)):
            if (i,j) in seen: continue
            seen.add(tuple(sorted((reverse[i],reverse[j]))))
            B=charts[j][-1]
            emb=B%3**t+(B//3**t)*27+(3**(b-1) if ext else 0)
            yield (t,ext,i,j),np.r_[A,emb].tolist()

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def clique(X,k,E,neg,add,extra=None):
    if len(X)<k: return False
    if k==1: return True
    np.fill_diagonal(E,False)
    if E.sum(axis=1).max()<k-1: return False
    adj=[int.from_bytes(b.tobytes(),"little") for b in
         np.packbits(E,axis=1,bitorder="little")]
    pos=np.full(len(neg),-1,np.int16); pos[X]=np.arange(len(X))
    sm=add[np.ix_(X,X)]
    third=pos[neg[sm]]
    extra_masks={}
    def rec(P,n,chosen):
        if n==1: return bool(P)
        if P.bit_count()<n: return False
        rest=P; order=[]; cols=[]; c=0
        while rest:
            c+=1; q=rest
            while q:
                bit=q&-q; i=bit.bit_length()-1
                order.append(i); cols.append(c)
                rest^=bit; q&=~(adj[i]|bit)
        for i,col in zip(reversed(order),reversed(cols)):
            if col<n: return False
            T=P&adj[i]
            if T.bit_count()>=n-1:
                for j in chosen:
                    z=int(third[i,j])
                    if z>=0: T&=~(1<<z)
                    if extra is not None:
                        s=int(sm[i,j])
                        if s not in extra_masks: extra_masks[s]=bits(extra(s))
                        T&=extra_masks[s]
                    if T.bit_count()<n-1: break
                if T.bit_count()>=n-1 and rec(T,n-1,chosen+(i,)): return True
            P&=~(1<<i)
        return False
    return rec((1<<len(X))-1,k,())

def prefix(D,H,r):
    n=2*r+3; _,_,neg,add=space(r); good=D[2,neg]==0
    sizes=H.sum(axis=1)
    # Choose m tail terms with at least k distinct sites. Their actual
    # sum tau must survive all simultaneous 0-,1-,2-,3-term deletions.
    ms=sorted(range(8,n+1),key=lambda m:(
        int(sizes[m])*int(sizes[m-1])*(1+int(sizes[m-2])),m))
    for m in ms[:4]:
        k=min(m,(n+1)//2)
        passed=False
        for tau in np.flatnonzero(H[m]):
            X=np.flatnonzero(good&H[m-1,add[tau,neg]])
            if len(X)<k: continue
            sm=add[np.ix_(X,X)]
            E=H[m-2,add[tau,neg[sm]]]&(~D[1,neg[sm]])
            def extra(s):
                return H[m-3,add[add[tau,neg[s]],neg[X]]]
            if clique(X,k,E,neg,add,extra):
                passed=True; break
        if not passed: return m
    return 0

@lru_cache(None)
def fibre_jobs(n,f):
    split=[(i+j+k,(i,j,k)) for i in range(f[0]+1) for j in range(f[1]+1)
           for k in range(j%3,f[2]+1,3) if i+j+k>=3]
    hs=tuple(sorted({h for h,_ in split}))
    jobs=[]
    for j,size in enumerate(f):
        if size<2: continue
        rel=tuple(sorted({h for h,s in split if 0<s[j]<size}))
        needs={}
        for h,s in split:
            t=s[j]
            if 0<t<size:
                k=min(max(t,size-t)+1,(size+1)//2)
                needs[h]=max(needs.get(h,0),k)
        jobs.append((size,rel,tuple(needs.items())))
    return hs,jobs

def fibres(H):
    n=17; _,_,neg,add=space(6); Q=len(neg)
    sz=H.sum(axis=1); delta={}; cache={}; survives=[]
    for h in range(3,n+1):
        X=np.flatnonzero(H[h]); d=np.ones(Q,bool)
        if 2*len(X)<=Q:
            d[:]=False; d[add[np.ix_(X,neg[X])]]=True
        delta[h]=d
    for a in range(n+1):
        for b in range(n-a+1):
            f=(a,b,n-a-b); hs,jobs=fibre_jobs(n,f)
            if any(not sz[h] for h in hs): continue
            if any(sz[h]<k for _,_,needs in jobs for h,k in needs): continue
            for size,rel,needs in jobs:
                dif=np.ones(Q,bool)
                for h in rel: dif&=delta[h]
                X=np.flatnonzero(dif); k=(size+1)//2
                if len(X)<k: break
                if len(X)<=110 and k>2:
                    key=(bits(dif),k)
                    if key not in cache:
                        cache[key]=clique(X,k,dif[add[np.ix_(X,neg[X])]],neg,add)
                    if not cache[key]: break
                ok=True
                for h,k in needs:
                    if k<=2 or sz[h]>90: continue
                    key=(h,k,bits(dif))
                    if key not in cache:
                        X=np.flatnonzero(H[h])
                        cache[key]=clique(X,k,dif[add[np.ix_(X,neg[X])]],neg,add)
                    if not cache[key]: ok=False; break
                if not ok: break
            else: survives.append(f)
    return survives

stats=Counter(); rem=[]
for t,ext in [(0,0),(1,1),(0,1)]:
    b=6-t+ext; _,gg,neg0,add0=space(b)
    for ID,M in models(t,ext):
        D=np.zeros((19,len(gg)),bool); D[0,0]=True
        for x in M: D[1:] |= D[:-1][:,add0[neg0[x]]]
        assert D[18,0]
        H=np.ones((18,len(gg)),bool); H[3:]=~D[:15]
        for r in range(b,8):
            n=2*r+3
            if D[3,0]:
                stats[r,t,ext,"triple"]+=1; continue
            if r==b:
                if any(not h.any() for h in H[3:n+1]):
                    stats[r,t,ext,"full layer"]+=1; continue
                if any(H[h].sum()<min(h+1,(n+1)//2) for h in range(3,n)):
                    stats[r,t,ext,"prefix sites"]+=1; continue
                m=prefix(D,H,r)
                if m:
                    stats[r,t,ext,"prefix simultaneous deletions"]+=1; continue
                rem.append((r,ID,M,"full span"))
            else:
                full=[h for h in range(3,n+1) if not H[h].any()]
                if any(h%3==0 and h+2<=n for h in full):
                    stats[r,t,ext,"cyclic EGZ"]+=1; continue
                f=fibres(H)
                if not f:
                    stats[r,t,ext,"cyclic fibre tests"]+=1; continue
                rem.append((r,ID,M,f))
            stats[r,t,ext,"open"]+=1
    print("finished placement",t,ext,"counts",
          {k:z for k,z in stats.items() if k[1:3]==(t,ext)},flush=True)
print("remaining models",len(rem),flush=True)
for r,ID,M,f in rem:
    print("residual",r,ID,"marks",M,"tail quotient profiles",
          f if isinstance(f,str) or len(f)<=12 else (len(f),f[:4]),flush=True)
```
