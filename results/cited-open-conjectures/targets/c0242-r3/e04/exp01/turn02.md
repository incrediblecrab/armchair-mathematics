```python
from pathlib import Path
src = r'''
from collections import defaultdict, Counter
from math import comb
import numpy as np
from sympy import primerange

Z = (0,0,0,0)
def cols(h,p):
    return [tuple(((-1 if (i-t)%2 else 1)*comb(h-3,i-t))%p
                  if 0 <= i-t <= h-3 else 0 for t in range(4))
            for i in range(h+1)]
def sig(bits,C,p):
    s=[0]*4
    while bits:
        b=bits&-bits
        c=C[b.bit_length()-1]
        for j in range(4): s[j]+=c[j]
        bits-=b
    return tuple(x%p for x in s)
def lin(p,*terms):
    return tuple(sum(a*v[j] for a,v in terms)%p for j in range(4))
def tab(C,p):
    a=np.empty((4,1<<len(C)),dtype=np.int32)
    a[:,0]=0
    for i,c in enumerate(C):
        b=1<<i
        np.add(a[:,:b],np.array(c,dtype=np.int32)[:,None],out=a[:,b:b*2])
    a%=p
    return a
def pack(a):
    s=a[0].astype(np.uint64)
    for j in (1,2,3):
        s <<= 14
        s |= a[j].astype(np.uint64)
    return s
def join(C,E,targets,p):
    # Enumerate all (u,v) with signature_C(u)+signature_E(v)=target mod p.
    A=tab(C,p)
    keys=pack(tab(E,p))
    order=np.argsort(keys)
    keys=keys[order]
    out={}
    for t in set(targets):
        pairs=[]
        for start in range(0,A.shape[1],1<<16):
            vals=pack((np.array(t,dtype=np.int32)[:,None]-A[:,start:start+(1<<16)])%p)
            lo=keys.searchsorted(vals)
            ii=np.flatnonzero(keys[np.minimum(lo,len(keys)-1)]==vals)
            hi=keys.searchsorted(vals[ii],side='right')
            for i,e in zip(ii,hi):
                pairs.extend((start+int(i),int(v)) for v in order[lo[i]:e])
        out[t]=pairs
    return out
def ends(n,limit=2000,cap=20):
    states=[(0,0)]
    length=0
    history=[]
    for p in reversed(list(primerange(n-limit,n-2))):
        h=n-p
        g=h+1-length
        if g>cap:
            print("ends stopped before p,g",p,g,flush=True)
            break
        C=cols(h,p)
        E=[tuple(-z%p for z in c) for c in reversed(C)]
        ts=[lin(p,(-1,sig(l,C,p)),(-1,sig(r,E,p))) for l,r in states]
        ext=join(C[length:],E[length:],ts,p)
        states=[(l|(a<<length),r|(b<<length))
                for (l,r),t in zip(states,ts) for a,b in ext[t]
                if not ((l|(a<<length))&1)]
        length=h+1
        history.append((length,len(states)))
        if len(states)>10000: break
    return length,states,history
def centers(n,length,ends,cap=20):
    # Keep a separate center relation for each compatible, unfolded end word.
    states=[(l,r,0) for l,r in ends]
    old=0; hist=[]
    for p in reversed(list(primerange((n-length+2)//2,n//2+1))):
        h=n-2*p
        if h<3 or h>=length: continue
        d=h+1
        g=(d-old)//2
        if max(g,d-old-g)>cap: 
            print("center stopped before p,g",p,g,flush=True)
            break
        C=cols(h,p)
        mask=(1<<d)-1
        ts=[lin(p,((p+1)//2,sig(l&mask,C,p)),((p+1)//2,sig(r&mask,C[::-1],p)),
                (-1,sig(c,C[g:g+old],p))) for l,r,c in states]
        ext=join(C[:g],C[g+old:],ts,p)
        states=[(l,r,a|(c<<g)|(b<<(g+old)))
                for (l,r,c),t in zip(states,ts) for a,b in ext[t]]
        old=d
        hist.append((p,d,len(states)))
        if len(states)>10000: break
    return old,states,hist
def shape(v,w):
    if v==0:return "0"
    if v==(1<<w)-1:return "1"
    if (v^(v>>1))&((1<<(w-1))-1)==(1<<(w-1))-1:return "alt"+str(v&1)
    return hex(v) if w<70 else "other"
'''
Path("vzgr_join_8247.py").write_text(src)
exec(src)
for n in (8247,8252,8253):
    print("n",n,flush=True)
    L,E,H=ends(n)
    print("end joins (length,count):",H,flush=True)
    print("end shapes:",Counter((shape(l,L),shape(r,L)) for l,r in E),flush=True)
    w,S,H=centers(n,L,E)
    print("center joins (p,width,count):",H,flush=True)
    print("joint shapes:",Counter((shape(l,L),shape(r,L),shape(c,w))
                                      for l,r,c in S).most_common(24),flush=True)
    ps=list(reversed(list(primerange(n-1800,n-2))))
    print("end gaps >20:",[(n-q,p-q) for p,q in zip(ps,ps[1:]) if p-q>20],flush=True)
```
