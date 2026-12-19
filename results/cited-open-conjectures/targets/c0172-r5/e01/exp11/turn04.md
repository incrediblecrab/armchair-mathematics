```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

K=(1,2,4,8)
cap=np.array([15 if m.bit_count()>=3 else m for m in range(16)])
lab=np.array([1+2*bool(m&4)+4*bool(m&8)+8*((m&12)==12) for m in range(16)],np.uint8)
S=[(a,c,i,o) for a,c in product(K,repeat=2) for i,o in product(range(1,16),repeat=2)
   if cap[i]==i and cap[o]==o and i&(1|c)==1|c and o&a==a]
N=len(S)
ix=np.full((9,9,16,16),-1)
for j,s in enumerate(S): ix[s]=j
pre=[[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
      and cap[i|u]==15 and cap[o|v]==15] for a,c,i,o in S]
post=[[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
       and (u==15 or u&i==i) and (v==15 or v&o==o)] for a,c,i,o in S]
def expand(D):
    L=np.stack([np.bitwise_or.reduce(D[ks],axis=0) for ks in pre])
    return np.stack([np.bitwise_or.reduce(L[:,ks],axis=1) for ks in post],axis=1)
@lru_cache(None)
def tris(a,b):
    if b<=a+1: return ((),)
    return tuple(l+r+((a,k,b),) for k in range(a+1,b)
                 for l in tris(a,k) for r in tris(k,b))
def hexraw(t):
    adj=[set() for _ in range(6)]
    for face in t:
        for i,j in combinations(face,2): adj[i].add(j); adj[j].add(i)
    D=np.zeros((N,N),np.uint8)
    for z in product(K,repeat=6):
        a,x,b,d,y,c=z
        m=[int(i<3) for i in range(6)]
        for i in range(6):
            for j in adj[i]: m[i]|=z[j]
        if any(m[i].bit_count()<min(3,len(adj[i])+int(i<3)) for i in (1,4)): continue
        D[ix[a,c,cap[m[0]],cap[m[5]]],ix[b,d,cap[m[2]],cap[m[3]]]] |= lab[a|x|b]
    return D
@lru_cache(None)
def path(e,p):
    if not p: return frozenset((a,b,a,b,a|b) for a,b in product(K,repeat=2))
    return frozenset((a,f,t,v,m|v) for a,f,r,t,m in path(e,p-1) for v in K
                     if (e|r|v).bit_count()>=3)
@lru_cache(None)
def paths(e,p,pos,value):
    return np.array([v for v in path(e,p) if v[pos]==value],dtype=int).reshape(-1,5).T
def fanraw(p,q):
    D=np.zeros((N,N),np.uint8)
    for a,d in product(K,repeat=2):
        _,f,r,b,m=paths(1|d,p,0,a)[:,:,None]
        c,g,t,_,n=paths(a,q,3,d)[:,None,:]
        L=ix[a,c,cap[1|f|n],cap[a|g]]
        R=ix[b,d,cap[1|d|r],cap[m|t]]
        assert (L>=0).all() and (R>=0).all()
        np.bitwise_or.at(D,(L,R),lab[m])
    return D

base={f'H{j}':expand(hexraw(t)) for j,t in enumerate(tris(0,5))}
extra={}
for p,q in product(range(11),range(8)):
    if p==q==1: continue
    D=fanraw(p,q)
    dest=base if p*q else extra
    for sign,T in (('+',D),('-',D.T)): dest[f'{p},{q}{sign}']=expand(T)
pop=np.array([i.bit_count() for i in range(16)],np.uint8)
def minmat(ms):
    keep={}
    for k in sorted(ms,key=lambda k:int(pop[ms[k]].sum())):
        m=ms[k]
        if not any(np.all((v&m)==v) for v in keep.values()): keep[k]=m
    return keep
def rows(M):
    return tuple(tuple(int.from_bytes(x,'little') for x in
                       np.packbits((M & (1<<h))!=0,axis=1,bitorder='little'))
                 for h in range(4))
def image(f,rr):
    v=0
    while f:
        b=f&-f
        v|=rr[b.bit_length()-1]
        f-=b
    return v
def step(F,R):
    f,x,y,z=F
    a,b,c,d=R
    return (image(f,a),image(x,a)|image(f,b),image(y,a)|image(f,c),
            image(z,a)|image(y,b)|image(x,c)|image(f,d))
def advance(fs,alphabet):
    fs={step(f,r) for f in fs for r in alphabet}
    a=[]
    for f in sorted(fs,key=lambda f:sum(x.bit_count() for x in f)):
        if not any(all((x&y)==x for x,y in zip(g,f)) for g in a): a.append(f)
    return a
def compatible(f,b):
    return bool((f[0]&b[3])|(f[1]&b[2])|(f[2]&b[1])|(f[3]&b[0]))
def rots(w):
    return (w,w[1:]+w[:1],w[2:]+w[:2])

for name,allm in [('positive',base),('including zero-length private paths',base|extra)]:
    ms=minmat(allm)
    keys=list(ms)
    R=[rows(m) for m in ms.values()]
    T=[rows(m.T) for m in ms.values()]
    J=range(len(R))
    print(name,'raw representatives',len(allm),'minimal projected alphabet',keys,flush=True)
    anchor0=(2,1,3,3)
    A=(1<<S.index(anchor0),0,0,0)
    F,B=[[ [A] ] for _ in range(2)]
    for l in range(3):
        F.append(advance(F[-1],R))
        B.append(advance(B[-1],T))
    print('fixed anchor',anchor0,'layer sizes',list(map(len,F)),list(map(len,B)),
          'lengths 2..6 universally rich:',
          [all(compatible(f,b) for f in F[n//2] for b in B[(n+1)//2]) for n in range(2,7)],
          flush=True)

    # Cover cyclic triples by actual rich diagonal entries. Rotation changes
    # only which spoke carries the anchor. Count labeled ordered triples.
    words=set(product(J,repeat=3))
    todo={min(rots(w)) for w in words}
    anchors=[anchor0]+[s for s in S if s[0] in (2,1) and s!=anchor0]
    for s in anchors:
        A=(1<<S.index(s),0,0,0)
        f=[step(A,r) for r in R]
        b1=[step(A,t) for t in T]
        b=[[step(b1[k],T[j]) for k in J] for j in J]
        failed={w for w in todo if not any(compatible(f[i],b[j][k]) for i,j,k in rots(w))}
        if failed!=todo:
            print('anchor',s,'newly certified rotation classes',len(todo)-len(failed),
                  'remaining ordered triples',sum(len(set(rots(w))) for w in failed),flush=True)
        todo=failed
        if not todo: break
    print('triples:',len(words),'ordered; unresolved cyclic representatives (up to 25):',
          [tuple(keys[i] for i in w) for w in sorted(todo)[:25]],'total unresolved classes',len(todo),
          flush=True)
```
