```python
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations, product
from math import comb, lcm, prod
import random
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import connected_components
from sympy.combinatorics import Permutation, PermutationGroup

# Each run is independent: construct and consume all permutations in memory.
dt = np.int16

def orbit(seed, ops, cap):
    pts = [seed]
    idx = {seed: 0}
    out = [[] for _ in ops]
    for v in pts:
        for i, op in enumerate(ops):
            w = op(v)
            if w not in idx:
                if len(pts) == cap:
                    raise ValueError(("orbit exceeds", cap))
                idx[w] = len(pts)
                pts.append(w)
            out[i].append(idx[w])
    return pts, np.asarray(out, dtype=dt)

def ree():
    A = ((2,-1,0,0),(-1,2,-1,0),(0,-2,2,-1),(0,0,-1,2))
    E = [tuple(int(i==j) for j in range(4)) for i in range(4)]
    def dot(u,v): return sum(x*y for x,y in zip(u,v))
    def add(u,v,k=1): return tuple(x+k*y for x,y in zip(u,v))
    roots, todo = set(E), deque(E)
    while todo:
        v = todo.popleft()
        for i in range(4):
            w = add(v,E[i],-dot(A[i],v))
            if w not in roots:
                roots.add(w)
                todo.append(w)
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
                    if comb(k+m,m)%2: C[j] ^= 1<<pos[add(b,a,m)]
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
    def mul(*L):
        C=[1<<i for i in range(52)]
        for M in L: C=[act(M,v) for v in C]
        return C
    X=[x(a) for a in E]
    S=[mul(u,x(tuple(-s for s in a)),u) for a,u in zip(E,X)]
    C=[mul(S[0],S[3]),mul(S[1],S[2],S[1],S[2]),
       mul(X[0],X[3]),mul(X[1],X[2],x(add(E[1],E[2])))]
    _,P=orbit(1<<pos[(2,3,4,2)],[lambda v,M=M:act(M,v) for M in C],1755)
    assert P.shape==(4,1755)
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
    ops=[lambda v:norm((v[1],v[2],v[0],v[4],v[5],v[3])),
         lambda v:norm(v[3:]+v[:3])]
    ops += [lambda v,t=t:long(v,t) for t in (1,2)]
    ops += [lambda v,t=t:short(v,t) for t in (1,2)]
    pts,P=orbit((1,0,0,0,0,0),ops,1365)
    idx={v:i for i,v in enumerate(pts)}
    line=tuple(sorted({idx[norm((a,0,0,0,b,0))]
                       for a,b in product(range(4),repeat=2) if a or b}))
    lines,Q=orbit(line,[lambda L,p=p:tuple(sorted(int(p[j]) for j in L)) for p in P],1365)
    assert P.shape==Q.shape==(6,1365)
    return P,np.asarray(lines,dtype=dt),Q

def subgroup(P,primes,K):
    n=P.shape[1]
    ident=np.arange(n,dtype=dt)
    rng=random.Random(31057)
    pool=list(P.copy())+[np.argsort(g).astype(dt) for g in P]
    def randg():
        for _ in range(12):
            i,j=rng.sample(range(len(pool)),2)
            pool[i]=pool[i][pool[j]] if rng.randrange(2) else pool[j][pool[i]]
        return pool[rng.randrange(len(pool))]
    stocks=[[] for _ in primes]
    for _ in range(1000):
        p=randg()
        seen=bytearray(n)
        c=[]
        for i in range(n):
            if not seen[i]:
                z=[]
                while not seen[i]:
                    z.append(i)
                    seen[i]=1
                    i=int(p[i])
                c.append(z)
        o=lcm(*(len(z) for z in c))
        for r,S in zip(primes,stocks):
            if o%r==0 and len(S)<35:
                g=ident.copy()
                for z in c:
                    s=(o//r)%len(z)
                    if s: g[z]=z[s:]+z[:s]
                S.append(g)
        if all(len(S)==35 for S in stocks): break
    edges=np.empty((n,2),dtype=np.int32)
    indptr=np.arange(0,2*n+1,2,dtype=np.int32)
    ones=np.ones(2*n,dtype=np.int8)
    for attempt in range(1,14001):
        a=rng.choice(stocks[0]); b0=rng.choice(stocks[1]); u=randg()
        b=np.argsort(u).astype(dt)[b0[u]]
        edges[:,0]=a; edges[:,1]=b
        mat=csr_matrix((ones,edges.ravel(),indptr),shape=(n,n))
        k,lab=connected_components(mat,directed=False)
        if k==1: continue
        lens=sorted(np.bincount(lab).tolist())
        if any(K%z for z in lens): continue
        G=PermutationGroup(Permutation(a.tolist()),Permutation(b.tolist()))
        if int(G.order())==K:
            print("subgroup",K,"pair",attempt,"orbits",lens,flush=True)
            return [a,b],lab
    raise RuntimeError("specified subgroup not found")

def inv(p):
    q=np.empty_like(p)
    q[p]=np.arange(len(p),dtype=dt)
    return q

def components(gens):
    n=len(gens[0])
    rows=np.tile(np.arange(n),len(gens))
    cols=np.asarray(gens).ravel()
    graph=csr_matrix((np.ones(len(rows),dtype=np.int8),(rows,cols)),shape=(n,n))
    return sorted(np.bincount(connected_components(graph,directed=False)[1]).tolist())

rng=random.Random(40601782)
def trans(gens,b):
    ident=np.arange(len(gens[0]),dtype=dt)
    pts=[b]; rows=[ident]
    loc=np.full(len(ident),-1,dtype=np.int32)
    loc[b]=0
    for i,x in enumerate(pts):
        for g in gens:
            y=int(g[x])
            if loc[y]<0:
                loc[y]=len(pts)
                pts.append(y)
                rows.append(g[rows[i]])
    return np.array(pts),np.stack(rows),loc

def schreier(gens,pts,T,loc):
    Ti=np.argsort(T,axis=1).astype(dt)
    ident=np.arange(T.shape[1],dtype=dt)
    sub=[]
    for _ in range(350):
        i=rng.randrange(len(T)); g=rng.choice(gens)
        s=Ti[loc[g[pts[i]]]][g[T[i]]]
        if np.any(s!=ident):
            sub.append(s)
            if len(sub)==16: break
    return sub

def chain(gens,target):
    if target==1: return []
    if not gens: return None
    ident=np.arange(len(gens[0]),dtype=dt)
    b=int(np.flatnonzero(gens[0]!=ident)[0])
    pts,T,loc=trans(gens,b)
    if target%len(T): raise ArithmeticError(("bad stabilizer index",target,len(T)))
    if len(T)==target: return [T]
    for _ in range(4):
        ch=chain(schreier(gens,pts,T,loc),target//len(T))
        if ch is not None: return [T]+ch
    return None

def two_point_hist(gens,base,index,H):
    pts,T,loc=trans(gens,base)
    assert len(T)==index
    for _ in range(8):
        ch=chain(schreier(gens,pts,T,loc),H//index)
        if ch is not None: break
    assert ch is not None and prod(map(len,ch))==H//index
    del T
    j=max(range(len(ch)),key=lambda j:len(ch[j]))
    T=ch[j]
    others=ch[j+1:]+ch[:j]
    ident=np.arange(T.shape[1],dtype=dt)
    hist=Counter()
    for rows in product(*others):
        v=ident
        for r in rows: v=v[r]
        freq=np.bincount(1+np.count_nonzero(T==inv(v),axis=1))
        hist.update({int(i):int(freq[i]) for i in np.flatnonzero(freq)})
    assert sum(hist.values())==H//index and hist[len(ident)+1]==1 and min(hist)>=2
    print("two-point stabilizer",H//index,"indices",list(map(len,ch)),
          "hist",sorted(hist.items()),flush=True)
    return hist

def test(name):
    if name=="Ru":
        P=ree()
        H,other,seedsize=35942400,2304,975
        K,lab=subgroup(P,(13,5),7800)
        L=P
    else:
        P,lines,Q=g24()
        H,other,seedsize=251596800,416,525
        K,lab=subgroup(P,(7,5),604800)
        lineidx={tuple(row):i for i,row in enumerate(lines)}
        Kdual=np.asarray([[lineidx[tuple(row)] for row in np.sort(g[lines],axis=1)]
                          for g in K],dtype=dt)
        opts=[components(K),components(Kdual)]
        print(name,"J2 orbits on both parabolics:",opts,flush=True)
        # 315 = 416 - 1 - 100 neighbors of an adjacent vertex lie
        # in the 1365-suborbit; J2 must preserve this subset.
        ok=[any(sum(t)==315 for k in range(len(o)+1) for t in combinations(o,k))
            for o in opts]
        assert ok.count(True)==1
        L=(P,Q)[ok.index(True)]
    counts=np.bincount(lab)
    ids=np.flatnonzero(counts==seedsize)
    assert len(ids)==1
    seed=np.flatnonzero(lab==ids[0]).astype(dt).tobytes()
    def image(s,g): return np.sort(g[np.frombuffer(s,dtype=dt)]).tobytes()
    keys,S=orbit(seed,[lambda s,g=g:image(s,g) for g in P],other)
    assert len(keys)==other
    m=L.shape[1]; n=1+m+other; N=H*n
    gens=list(np.concatenate((L,S+m),axis=1))
    print(name,"degree",n,"subdegrees",(1,m,other),flush=True)
    inc=Counter()
    for b,index in ((0,m),(m,other)):
        hist=two_point_hist(gens,b,index,H)
        for f,a in hist.items(): inc[f]+=index*a
    hh={}
    for f,a in inc.items():
        assert a%(f-1)==0
        hh[f]=a//(f-1)
    hh[1]=H-sum(hh.values())
    gh={}
    for f,a in hh.items():
        assert a>=0 and n*a%f==0
        gh[f]=n*a//f
    D=gh[0]=N-sum(gh.values())
    moments=tuple(sum(a*f**k for f,a in gh.items()) for k in (0,1,2))
    assert moments==(N,N,3*N)
    print(name,"ambient histogram",sorted(gh.items()),flush=True)
    print("RESULT",name,"D",D,"delta",Fraction(D,N),"325D-89N",325*D-89*N,
          "moments",moments,flush=True)

for name in ("Ru","Suz"):
    try:
        test(name)
    except (AssertionError,ValueError,RuntimeError,ArithmeticError) as err:
        import traceback
        print("FAILED",name,repr(err),flush=True)
        traceback.print_exc()
```
