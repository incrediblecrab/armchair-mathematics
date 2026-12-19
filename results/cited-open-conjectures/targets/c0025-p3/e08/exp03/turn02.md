```python
import os, tempfile, math, random, itertools
from collections import deque
from pathlib import Path
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

work = Path(tempfile.mkdtemp(prefix="ru_suz_rank3_", dir="."))
print("DATA", work.resolve(), flush=True)

def orbit_perms(start, ops, limit):
    pts = [start]
    idx = {start: 0}
    out = [[] for _ in ops]
    for v in pts:
        for i, op in enumerate(ops):
            w = op(v)
            if w not in idx:
                if len(pts) >= limit:
                    raise ValueError(("orbit exceeds", limit))
                idx[w] = len(pts)
                pts.append(w)
            out[i].append(idx[w])
    return pts, np.array(out, dtype=np.int16)

def ree():
    A = ((2,-1,0,0),(-1,2,-1,0),(0,-2,2,-1),(0,0,-1,2))
    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    def dot(u,v): return sum(x*y for x,y in zip(u,v))
    def add(u,v,k=1): return tuple(x+k*y for x,y in zip(u,v))
    roots = set(E)
    queue = deque(E)
    while queue:
        v = queue.popleft()
        for i in range(4):
            w = add(v,E[i],-dot(A[i],v))
            if w not in roots:
                roots.add(w)
                queue.append(w)
    R = sorted(roots)
    pos = {v:i for i,v in enumerate(R)}
    assert len(R)==48
    lens = (2,2,1,1)
    def x(a):
        l = sum(a[i]*lens[i]*dot(A[i],a) for i in range(4))//2
        h = [a[i]*lens[i]//l for i in range(4)]
        C = [1<<i for i in range(52)]
        neg = tuple(-s for s in a)
        for j,b in enumerate(R):
            if b==neg:
                C[j] ^= (1<<pos[a]) | sum(1<<(48+i) for i in range(4) if h[i]%2)
            elif b!=a:
                k=0
                while add(b,a,-k-1) in pos: k+=1
                m=1
                while add(b,a,m) in pos:
                    if math.comb(k+m,m)%2: C[j] ^= 1<<pos[add(b,a,m)]
                    m+=1
        for i in range(4):
            if dot(A[i],a)%2: C[48+i] ^= 1<<pos[a]
        return C
    def act(C,v):
        w=0
        while v:
            bit=v&-v
            w ^= C[bit.bit_length()-1]
            v-=bit
        return w
    def prod(*L):
        C=[1<<i for i in range(52)]
        for M in L: C=[act(M,v) for v in C]
        return C
    X=[x(a) for a in E]
    S=[prod(u,x(tuple(-s for s in a)),u) for a,u in zip(E,X)]
    C=[prod(S[0],S[3]),prod(S[1],S[2],S[1],S[2]),
       prod(X[0],X[3]),prod(X[1],X[2],x(add(E[1],E[2])))]
    _,P=orbit_perms(1<<pos[(2,3,4,2)],[lambda v,M=M:act(M,v) for M in C],1755)
    assert P.shape[1]==1755
    return P

def g24():
    mult=((0,0,0,0),(0,1,2,3),(0,2,3,1),(0,3,1,2))
    def norm(v):
        a=next(x for x in v if x)
        return tuple(mult[(0,1,3,2)[a]][x] for x in v)
    def long(v,t):
        w=list(v)
        w[0]^=mult[t][v[1]]
        w[4]^=mult[t][v[3]]
        return norm(w)
    def short(v,t):
        w=list(v)
        w[0]^=mult[mult[t][t]][v[3]]
        w[5]^=mult[t][v[1]]
        w[4]^=mult[t][v[2]]
        return norm(w)
    ops=[lambda v:(v[1],v[2],v[0],v[4],v[5],v[3]),
         lambda v:v[3:]+v[:3]]
    ops=[lambda v,op=op:norm(op(v)) for op in ops]
    ops += [lambda v,t=t:long(v,t) for t in (1,2)]
    ops += [lambda v,t=t:short(v,t) for t in (1,2)]
    pts,P=orbit_perms((1,0,0,0,0,0),ops,1365)
    assert len(pts)==1365
    idx={v:i for i,v in enumerate(pts)}
    line=tuple(sorted({idx[norm((a,0,0,0,b,0))]
                       for a,b in itertools.product(range(4),repeat=2) if a or b}))
    lines,Q=orbit_perms(line,[lambda L,p=p:tuple(sorted(int(p[j]) for j in L)) for p in P],1365)
    assert len(lines)==1365
    np.save(work/"Suz_lines.npy",np.array(lines,dtype=np.int16))
    return P,Q

def subgroup(name,P,primes,K):
    n=P.shape[1]
    ident=np.arange(n,dtype=np.int16)
    rng=random.Random(31057)
    pool=list(P.copy())+[np.argsort(g).astype(np.int16) for g in P]
    def randg():
        for _ in range(12):
            i,j=rng.sample(range(len(pool)),2)
            pool[i]=pool[i][pool[j]] if rng.randrange(2) else pool[j][pool[i]]
        return pool[rng.randrange(len(pool))]
    def cycles(p):
        seen=bytearray(n)
        L=[]
        for i in range(n):
            if not seen[i]:
                c=[]
                while not seen[i]:
                    c.append(i)
                    seen[i]=1
                    i=int(p[i])
                L.append(c)
        return L
    stocks=[[] for _ in primes]
    for _ in range(1000):
        c=cycles(randg())
        o=math.lcm(*(len(z) for z in c))
        for p,S in zip(primes,stocks):
            if o%p==0 and len(S)<35:
                g=ident.copy()
                for z in c:
                    s=(o//p)%len(z)
                    if s: g[z]=z[s:]+z[:s]
                S.append(g)
        if all(len(S)==35 for S in stocks): break
    assert all(stocks)
    indptr=np.arange(0,2*n+1,2,dtype=np.int32)
    edges=np.empty((n,2),dtype=np.int32)
    ones=np.ones(2*n,dtype=np.int8)
    tried=set()
    for attempt in range(1,14001):
        a=rng.choice(stocks[0]); b0=rng.choice(stocks[1])
        u=randg()
        b=np.argsort(u).astype(np.int16)[b0[u]]
        edges[:,0]=a; edges[:,1]=b
        mat=csr_matrix((ones,edges.ravel(),indptr),shape=(n,n))
        k,lab=connected_components(mat,directed=False)
        if k==1: continue
        lens=tuple(sorted(np.bincount(lab).tolist()))
        if lens in tried or any(K%z for z in lens): continue
        grp=PermutationGroup(Permutation(a.tolist()),Permutation(b.tolist()))
        order=int(grp.order())
        print(name,"pair",attempt,"orbit lengths",lens,"order",order,flush=True)
        if order==K:
            np.savez(work/(name+"_sub.npz"),gens=np.array([a,b]),labels=lab)
            return
        if name=="Suz" and max(lens)<100: tried.add(lens)
    print(name,"no subgroup found",flush=True)

for name in ("Ru","Suz"):
    if name=="Ru":
        P=ree()
    else:
        P,Q=g24()
        np.save(work/"Suz_dual.npy",Q)
    np.save(work/(name+"_H.npy"),P)
    print(name,"constructed stabilizer generators, shape",P.shape,flush=True)
    subgroup(name,P,(13,5) if name=="Ru" else (7,5),7800 if name=="Ru" else 604800)
```
