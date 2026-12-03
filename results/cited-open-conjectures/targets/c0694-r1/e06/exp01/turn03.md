```python
from pathlib import Path
import sys
sys.path.insert(0,str(Path.cwd()))
import rootmom16 as m
src=r'''
import numpy as np
from itertools import permutations, combinations
import rootmom16 as m
from functools import lru_cache

@lru_cache(None)
def slots(k):
    if k==0: return np.empty((1,0),dtype=np.int8)
    base=[]
    for v in permutations(range(k)):
        j=0
        for s in m.shapes[k]:
            if v[j]!=min(v[j:j+s]): break
            j+=s
        else: base.append(v)
    sets=np.array(list(combinations(range(m.N),k)),dtype=np.int8)
    return sets[:,np.array(base)].reshape(-1,k)

@lru_cache(None)
def table(h,k):
    base=h+1
    t=np.full(base**k,-1,dtype=np.int32)
    for pat,i in m.lookup[h,k].items():
        code=0
        for e in pat: code=code*base+(h if e==9 else e)
        t[code]=i
    return t

def orbit_vec(h,a,k):
    f=np.full(m.N,h,dtype=np.int32)
    f[list(a)]=np.arange(h,dtype=np.int32)
    b=slots(k); codes=np.zeros(len(b),dtype=np.int32)
    for j in range(k):
        codes*=h+1; codes+=f[b[:,j]]
    return table(h,k)[codes]

def gram(pin):
    keys=[(k,i) for k in m.K for i in range(len(m.reps[pin,k]))]
    start={k:keys.index((k,0)) for k in m.K}; d=len(keys)
    cls={k:orbit_vec(pin,tuple(range(pin)),k) for k in m.K}
    sizes=np.concatenate([np.bincount(cls[k],minlength=len(m.reps[pin,k])) for k in m.K])
    G=np.zeros((d,d,m.D),dtype=np.int64)
    for i,(h,oi) in enumerate(keys):
        a=m.reps[pin,h][oi]
        for k in m.K:
            n=len(m.reps[h,k]); v=orbit_vec(h,a,k)
            counts=np.bincount(n*cls[k]+v,minlength=n*len(m.reps[pin,k])).reshape(-1,n)
            for u in range(n):
                j=m.vid.get(m.find((h,k,u)),-1)
                if j>=0: G[i,start[k]:start[k]+len(counts),j]+=counts[:,u]*sizes[i]
    assert np.array_equal(G,G.transpose(1,0,2))
    return G,sizes,keys

if __name__=="__main__":
    G,sizes,keys=gram(4)
    np.savez_compressed("rootgram4.npz",G=G,s=sizes,keys=np.array(keys))
    print("orbit sizes by type",[(k,int(sum(s for s,(h,i) in zip(sizes,keys) if h==k))) for k in m.K])
    print("Gram",G.shape,"nonzero coefficients",np.count_nonzero(G))
    # Verify that the exact cover of the pinned q yields a Gram null vector.
    t=np.zeros(len(keys),dtype=np.int64); t[0]=-1
    q=m.perm(4,tuple(range(4)))
    hits=np.zeros(len(keys),dtype=np.int64)
    for u,v in combinations(range(m.N),2):
        p=list(q); p[u],p[v]=p[v],p[u]
        typ,l=m.desc(p)
        if typ in ((5,),(4,2)): hits[keys.index((len(l),m.orb(4,tuple(range(4)),len(l),l)))]+=1
    assert all(c==0 or c==s for c,s in zip(hits,sizes))
    t[hits>0]=1
    print("pinned cover on sum coordinates",[(keys[i],int(t[i]),int(sizes[i])) for i in np.flatnonzero(t)])
    for sign in [1,-1]:
        c=np.zeros(m.D); c[m.marg[5]]=sign
        x=m.lp(c).x
        B=(G@x)/np.sqrt(sizes[:,None]*sizes[None,:])
        print("endpoint Gram eigenvalue range",np.linalg.eigvalsh(B)[[0,-1]],
              "pinned kernel residual",np.max(abs((G@x)@t)))
'''
p=Path("rootgram16.py")
p.write_text(src)
exec(compile(src,str(p),"exec"),{"__name__":"__main__"})
import importlib.util
print("solver libraries",[(s,importlib.util.find_spec(s) is not None) for s in ("cvxpy","clarabel","scs","cvxopt","flint","sympy")])
```
