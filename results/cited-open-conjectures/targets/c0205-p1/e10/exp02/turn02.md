```python
import random, time, itertools
from collections import Counter
import numpy as np

def ix(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def tr(a, n=None):
    n = len(a) if n is None else n
    t = [0]*n
    for i,r in enumerate(a):
        for j in ix(r):
            t[j] |= 1<<i
    return t

def safe(a,t,u,v):
    f,g = a[u],t[v]
    common = f & g
    k = 4-common.bit_count()
    if k <= 0:
        return True
    def test(av,k):
        x,y = f&av,g&av
        if min(x.bit_count(),y.bit_count()) < k:
            return False
        seen=x
        layers=[]
        while not x&y:
            layers.append(x)
            nb=0
            for i in ix(x):
                nb |= a[i]
            x=nb&av&~seen
            if not x:
                return False
            seen |= x
        if k==1:
            return True
        b=(x&y)&-(x&y)
        path=b
        for layer in reversed(layers):
            z=t[b.bit_length()-1]&layer
            b=z&-z
            path |= b
        return all(test(av^(1<<i),k-1) for i in ix(path))
    return test(((1<<len(a))-1)&~(common|(1<<u)|(1<<v)),k)

def maximum(rows):
    n=len(rows)
    own=[-1]*n
    def aug(i,seen):
        for j in ix(rows[i]):
            if j not in seen:
                seen.add(j)
                if own[j]<0 or aug(own[j],seen):
                    own[j]=i
                    return True
        return False
    for i in range(n):
        aug(i,set())
    return [(i,j) for j,i in enumerate(own) if i>=0]

def choose_diagonal(rows, H, K, rng, bias):
    n=len(rows)
    order=list(range(n))
    rng.shuffle(order)
    lists=[]
    for i,r in enumerate(rows):
        l=list(ix(r))
        rng.shuffle(l)
        if bias:
            l.sort(key=lambda j: ((i in H)==(j in K)) != (bias==1))
        lists.append(l)
    own=[-1]*n
    def aug(i,seen):
        for j in lists[i]:
            if own[j]<0:
                own[j]=i
                return True
        for j in lists[i]:
            if j not in seen:
                seen.add(j)
                if aug(own[j],seen):
                    own[j]=i
                    return True
        return False
    assert all(aug(i,set()) for i in order)
    return own  # column -> row

def strip(G,H,K,rng,bias):
    n=len(G)
    owner=choose_diagonal(G,H,K,rng,bias)
    a=[sum(1<<owner[j] for j in ix(row) if owner[j]!=i) for i,row in enumerate(G)]
    t=tr(a)
    K={owner[j] for j in K}
    edges=[(i,j) for i,row in enumerate(a) for j in ix(row)]
    rng.shuffle(edges)
    typ=rng.randrange(6)
    if typ<4:
        # Keep high-to-low and low-to-high arcs late in the shuffled order.
        edges.sort(key=lambda e: int((e[0] in H)!=(e[1] in K))*2+
                   int(typ<2 and (e[0] in H)==bool(typ)))
    elif typ==4:
        edges.sort(key=lambda e: (e[0] in H) or (e[1] in K))
    for u,v in edges:
        if min(a[u].bit_count(),t[v].bit_count())==4:
            continue
        a[u]^=1<<v
        t[v]^=1<<u
        if not safe(a,t,u,v):
            a[u]|=1<<v
            t[v]|=1<<u
    return a,t

def blocks(n,rng):
    # A and C are row and column halves, not necessarily of the same size.
    # In direction A -> complement(C) use exactly 4+|A|-|C| independent
    # links. Thus every pure row subset expands by four; a mixed one sees all.
    r=rng.randint(5,n-5)
    c=rng.randint(max(5,r-3),min(n-5,r+3))
    rr=[list(range(r)),list(range(r,n))]
    cc=[list(range(c)),list(range(c,n))]
    G=[0]*n
    H,K=set(),set()
    for b in (0,1):
        m=sum(1<<j for j in cc[b])
        for i in rr[b]:
            G[i]=m
        q=4+len(rr[b])-len(cc[b])
        s=rng.sample(rr[b],q)
        z=rng.sample(cc[1-b],q)
        H.update(s)
        K.update(z)
        for i,j in zip(s,z):
            G[i]|=1<<j
    return G,H,K

def pivot_host(n,rng):
    # Start with two bidirected complete bipartite blocks, port side of
    # size four each, joined by independent port permutations each way.
    # Pivoting on an edge (i,j) replaces it by the full bypass rectangle,
    # then drops row i and column j. Expansion by 4 is preserved: a row
    # set T seeing j now sees N(T union {i}) minus j; one not seeing j
    # loses nothing. At the upper size boundary use monotonicity.
    m=n+1
    split=8
    rr=[list(range(0,split)),list(range(split,m))]
    G=[1<<i for i in range(m)]
    H=set(rr[0][:4]+rr[1][:4])
    for b in (0,1):
        p,L=rr[b][:4],rr[b][4:]
        opp=rng.sample(rr[1-b][:4],4)
        for i,j in zip(p,opp):
            G[i]|=(1<<j)|sum(1<<l for l in L)
        for l in L:
            G[l]|=sum(1<<i for i in p)
    i=rng.randrange(m)
    j=rng.choice(list(ix(G[i])))
    if rng.randrange(3)==0:
        j=i
    def project(x):
        return (x & ((1<<j)-1)) | ((x>>(j+1))<<j)
    G2=[project(row | (G[i] if row&(1<<j) else 0))
        for h,row in enumerate(G) if h!=i]
    return G2,{x-int(x>i) for x in H if x!=i},{x-int(x>j) for x in H if x!=j}

pop=np.array([i.bit_count() for i in range(1<<16)],dtype=np.int16)
def unions(rows):
    z=np.zeros(1<<len(rows),dtype=np.uint32)
    for i,r in enumerate(rows):
        m=1<<i
        z[m:2*m]=z[:m]|r
    return z

def analyze(a,t):
    n=len(a)
    G=[r|1<<i for i,r in enumerate(a)]
    N=unions(G)
    p=pop[:len(N)]
    slack=pop[N]-p-4
    valid=(p>=1)&(p<=n-4)
    assert np.all(slack[valid]>=0)
    tight=np.flatnonzero(valid&(slack==0))
    R=sum(1<<i for i in range(n) if not np.any(
        ((tight & (1<<i))!=0)&((tight&t[i])==0)))
    L=sum(1<<j for j in range(n) if t[j].bit_count()==4)
    assert not R&L
    adj=[0 if R&(1<<i) else r&~R&(~L if a[i].bit_count()==4 else -1)
         for i,r in enumerate(G)]
    mat=maximum(adj)
    d=n-R.bit_count()-len(mat)
    owner=dict((j,i) for i,j in mat)
    U=set(range(n))-set(ix(R))-{i for i,j in mat}
    while True:
        V={j for i in U for j in ix(adj[i])}
        W=U|{owner[j] for j in V if j in owner}
        if W==U:
            break
        U=W
    assert len(U)-len(V)==d
    return d,list(ix(R)),mat,sorted(U),sorted(V)

def reach(a,u,live):
    f=seen=1<<u
    while f:
        nb=0
        for i in ix(f):
            nb|=a[i]
        f=nb&live&~seen
        seen|=f
    return seen

def certify(a):
    n=len(a)
    t=tr(a)
    full=(1<<n)-1
    ss=[sum(1<<i for i in h) for k in range(4) for h in itertools.combinations(range(n),k)]
    for s in ss:
        av=full^s
        u=next(ix(av))
        assert reach(a,u,av)==reach(t,u,av)==av
    w=[]
    for u,row in enumerate(a):
        for v in ix(row):
            a[u]^=1<<v
            if row.bit_count()==4:
                s=a[u]
            elif t[v].bit_count()==4:
                s=t[v]^(1<<u)
            else:
                s=next(s for s in ss if not s&((1<<v)|(1<<u))
                       and not reach(a,u,full^s)&(1<<v))
            assert s.bit_count()<=3 and not s&((1<<v)|(1<<u))
            assert not reach(a,u,full^s)&(1<<v)
            w.append((u,v,s))
            a[u]=row
    return len(ss),w

def run():
    start=time.monotonic()
    stats, best={},{}
    for tno in range(10000):
        for n in (15,16):
            for mode in (0,1):
                rng=random.Random(310000000*n+2000000*mode+tno)
                G,H,K=(blocks if mode==0 else pivot_host)(n,rng)
                a,t=strip(G,H,K,rng,rng.randrange(3))
                count,dhist=stats.setdefault((n,mode),(Counter(),Counter()))
                low=sum(x.bit_count()==4 for x in a+t)
                count[low]+=1
                if low>n:
                    continue
                d,R,M,U,V=analyze(a,t)
                dhist[d]+=1
                key=(n,mode)
                if key not in best or d<best[key][0]:
                    checks,w=certify(a)
                    best[key]=(d,tno,list(a),low,R,M,U,V,checks,len(w))
                if d==0:
                    perm=dict(M+[(i,i) for i in R])
                    D=[sum(1<<j for j in range(n) if i!=j and
                           (a[i]|1<<i)&(1<<perm[j])) for i in range(n)]
                    assert all(min(r.bit_count(),s.bit_count())>=4 and max(
                        r.bit_count(),s.bit_count())>4 for r,s in zip(D,tr(D)))
                    print("COUNTEREXAMPLE",n,mode,tno,a,perm,D,certify(D),flush=True)
                    return
        if time.monotonic()-start>235:
            break
    for key,(counts,dhist) in stats.items():
        print(key,"seeds",sum(counts.values()),"min low",min(counts),
              "passing",sum(dhist.values()),"deficiencies",sorted(dhist.items()))
    print("best (d,trial,outmasks,low,R,M,U,V,checks,arcs):",best)
run()
```
