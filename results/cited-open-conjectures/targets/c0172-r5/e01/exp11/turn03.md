```python
from itertools import product, combinations
from functools import lru_cache
import numpy as np

K = (1,2,4,8)
cap = np.array([15 if m.bit_count() >= 3 else m for m in range(16)])
lab = np.array([sum(1<<j for j in range(16) if j&m==j) for m in range(16)],np.uint16)
S = [(a,c,i,o) for a,c in product(K,repeat=2) for i,o in product(range(1,16),repeat=2)
     if cap[i]==i and cap[o]==o and i&(1|c)==1|c and o&a==a]
N = len(S)
ix = np.full((9,9,16,16),-1)
for j,s in enumerate(S): ix[s]=j
pre = [[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
        and cap[i|u]==15 and cap[o|v]==15] for a,c,i,o in S]
post = [[k for k,(b,d,u,v) in enumerate(S) if (a,c)==(b,d)
         and (u==15 or u&i==i) and (v==15 or v&o==o)] for a,c,i,o in S]
def expand(D):
    L = np.stack([np.bitwise_or.reduce(D[ks],axis=0) for ks in pre])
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
    D=np.zeros((N,N),np.uint16)
    for z in product(K,repeat=6):
        a,x,b,d,y,c=z
        m=[int(i<3) for i in range(6)]
        for i in range(6):
            for j in adj[i]: m[i]|=z[j]
        if any(m[i].bit_count()<min(3,len(adj[i])+int(i<3)) for i in (1,4)): continue
        D[ix[a,c,cap[m[0]],cap[m[5]]],ix[b,d,cap[m[2]],cap[m[3]]]] |= lab[a|x|b]
    return D

# p counts private vertices. Extending by one checks the previous endpoint
# as a newly private vertex with fixed external neighbor mask e.
@lru_cache(None)
def path(e,p):
    if not p: return frozenset((a,b,a,b,a|b) for a,b in product(K,repeat=2))
    return frozenset((a,f,t,v,m|v) for a,f,r,t,m in path(e,p-1) for v in K
                     if (e|r|v).bit_count()>=3)
for e in set(K)|{1|d for d in K}:
    k,period=(4,4) if e.bit_count()==1 else (7,1)
    assert path(e,k)==path(e,k+period)
@lru_cache(None)
def paths(e,p,pos,value):
    return np.array([v for v in path(e,p) if v[pos]==value],dtype=int).reshape(-1,5).T
def fanraw(p,q):
    D=np.zeros((N,N),np.uint16)
    for a,d in product(K,repeat=2):
        _,f,r,b,m=paths(1|d,p,0,a)[:,:,None]
        c,g,t,_,n=paths(a,q,3,d)[:,None,:]
        if not m.size or not n.size: continue
        L=ix[a,c,cap[1|f|n],cap[a|g]]
        R=ix[b,d,cap[1|d|r],cap[m|t]]
        assert L.min()>=0 and R.min()>=0
        np.bitwise_or.at(D,(L,R),lab[m])
    return D

hexes=[hexraw(t) for t in tris(0,5)]
M={f'H{j}':expand(D) for j,D in enumerate(hexes)}
for p,q in product(range(1,11),range(1,8)):
    D=fanraw(p,q)
    if p==q==1:
        print("unit fan +,- hex indices:",
              [[i for i,H in enumerate(hexes) if np.array_equal(H,T)] for T in (D,D.T)])
        assert all(any(np.array_equal(H,T) for H in hexes) for T in (D,D.T))
    else:
        for sign,T in (('+',D),('-',D.T)): M[f'{p},{q}{sign}']=expand(T)
pop=np.array([i.bit_count() for i in range(256)],dtype=np.uint8)
def minmat(ms):
    keep={}
    for k in sorted(ms,key=lambda k:int(pop[ms[k].view(np.uint8)].sum())):
        m=ms[k]
        if not any(np.all((v&m)==v) for v in keep.values()): keep[k]=m
    return keep
full=minmat(M)
print("full-mask alphabet",len(M),"minimal",len(full),list(full),flush=True)

# Keep only witness bits for subsets of {4,8}; color 2 is provided by the anchor.
project=np.zeros(65536,np.uint8)
v=np.arange(65536)
for j,h in enumerate((0,4,8,12)): project|=(((v>>h)&1)<<j).astype(np.uint8)
small=minmat({k:project[m] for k,m in full.items()})
print("projected minimal",len(small),list(small),flush=True)
def rows(M):
    return tuple(tuple(int.from_bytes(x,'little') for x in
                       np.packbits((M & (1<<h))!=0,axis=1,bitorder='little'))
                 for h in range(4))
fw,bw=[[rows(m.T if rev else m) for m in small.values()] for rev in (False,True)]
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
def universal(F,B,h):
    return all(any(f[u]&b[h^u] for u in range(4) if u&h==u)
               for f in F for b in B)
for anchor in [(2,1,3,3),(2,1,3,6),(2,4,5,3),(2,1,15,3)]:
    A=(1<<S.index(anchor),0,0,0)
    F,B=[[ [A] ] for _ in range(2)]
    for l in range(3):
        F.append(advance(F[-1],fw))
        B.append(advance(B[-1],bw))
    checks=[(n,universal(F[n//2],B[(n+1)//2],0),
             universal(F[n//2],B[(n+1)//2],3)) for n in range(2,7)]
    print("anchor",anchor,"layers",list(map(len,F)),list(map(len,B)),
          "(length,all plain,all rich)",checks,flush=True)
    if checks[0][1] and checks[2][2] and checks[3][2]: break
```
