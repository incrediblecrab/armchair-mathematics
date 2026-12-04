```python
from itertools import product, permutations, combinations
from functools import lru_cache
import time
import numpy as np

start = time.monotonic()
base = {
    "D02":[(0,1,2),(0,2,3)], "D13":[(0,1,3),(1,2,3)],
    "C":[(i,(i+1)%4,4) for i in range(4)],
    "O02":[(0,1,4),(0,4,3),(2,3,5),(2,5,1),(1,5,4),(3,4,5)]
}
base["O13"]=[tuple((v+1)%4 if v<4 else v for v in f) for f in base["O02"]]
def variants():
    for name,F in base.items():
        n=1+max(map(max,F))
        tri=next(f for f in F if {1,2}<=set(f))
        p,=set(tri)-{1,2}
        rest=[f for f in F if f!=tri]
        yield name,F
        yield name+"-notch",rest
        yield name+"-ear",F+[(1,2,n)]
        for ell in (2,3):
            path=[1]+list(range(n,n+ell-1))+[2]
            yield name+"-fan"+str(ell),rest+[(p,u,v) for u,v in zip(path,path[1:])]

def outer_ok(x,y):
    if 0 in (x,y): return True
    if 1 in (x,y): return (y if x==1 else x) in (1,3,4,5)
    return min(x,y)>=3 and (x-3)%3!=(y-3)%3
pop=np.array([i.bit_count() for i in range(16)])
lookup=np.zeros((4,3,16),int)
for a,e,m in product(range(4),range(3),range(16)):
    if not (m>>a)&1: continue
    r=m^(1<<a)
    if pop[m]>=3: t=0
    elif not r: t=1 if e==0 else 2
    else:
        c=r.bit_length()-1
        t=3+c-int(c>a)+3*int(e>=2)
    lookup[a,e,m]=t

def profiles(F):
    n=max(4,1+max(map(max,F)))
    adj=[set() for _ in range(n)]
    for u,v in [(0,1),(0,3),(2,3)]+[p for f in F for p in combinations(f,2)]:
        adj[u].add(v); adj[v].add(u)
    free=[i for i in range(n) if i not in (0,3)]
    A=np.empty((4**len(free),n),dtype=np.uint8)
    A[:,0],A[:,3]=1,2
    A[:,free]=np.array(list(product(range(4),repeat=len(free))))
    B=np.left_shift(np.uint8(1),A)
    raw=np.column_stack([np.bitwise_or.reduce(B[:,list(nb)],axis=1) for nb in adj])
    fm=[np.bitwise_or.reduce(B[:,list(f)],axis=1) for f in F]
    for g in range(1<<len(F)):
        seen,ok=raw.copy(),np.ones(len(A),bool)
        deg=list(map(len,adj))
        for j,f in enumerate(F):
            if (g>>j)&1:
                ok &= pop[fm[j]]==3
                for v in f:
                    seen[:,v] |= 15^fm[j]
                    deg[v]+=1
        for v in range(4,n):
            ok &= pop[seen[:,v]]>=min(3,deg[v])
        # Without hub guards each inner seam sees 0 from the hub plus at
        # least the opposite inner color d. Its only possible failure on
        # gluing is for both sides to supply no nonzero color other than d.
        yield (g,A[ok,1],A[ok,2],lookup[1,min(2,deg[1]-1),seen[ok,1]],
               lookup[2,min(2,deg[2]-1),seen[ok,2]],
               ((seen[ok,0]&~np.uint8(5))==0).astype(int),
               ((seen[ok,3]&~np.uint8(3))==0).astype(int))
        # d=2 at the left of the canonical sector and d=1 at the right;
        # both are rank 1 in the sorted list of other nonzero inner colors.

def minimal(xs):
    ans=[]
    for x in sorted(set(xs),key=int.bit_count):
        if not any(x&y==y for y in ans): ans.append(x)
    return ans

def experiment(h):
    # h=1: all hub faces guarded. h=3: no hub guards assumed; seek
    # colorings that also extend to EVERY independently chosen hub guard.
    H,K,N=9*h,36*h,108*h
    bytewidth=(N+7)//8
    width=8*bytewidth
    mrow=(1<<N)-1
    def pack(a):
        return int.from_bytes(np.packbits(a,axis=1,bitorder="little").tobytes(),"little")
    def unpack(t):
        a=np.frombuffer(t.to_bytes(K*bytewidth,"little"),dtype=np.uint8).reshape(K,bytewidth)
        return np.unpackbits(a,axis=1,count=N,bitorder="little").astype(bool)
    def rows(t,k):
        return tuple((t>>(width*i))&mrow for i in range(k))
    J=np.array([[outer_ok(x//h,y//h) and
                 (h==1 or not (x%h==y%h!=0)) for y in range(H)] for x in range(H)])
    D=np.array([[np.all(~J[y]|J[x]) for y in range(H)] for x in range(H)])
    def order(a,p):
        nonzero=[x for x in (1,2,3) if x!=a]
        rr=[p[c]-int(p[c]>p[a]) for c in range(4) if c!=a]
        o=[0,1,2]+[3+i for i in rr]+[6+i for i in rr]
        nn=[x for x in (1,2,3) if x!=p[a]]
        z=[0] if h==1 else [0]+[1+nn.index(p[c]) for c in nonzero]
        return np.array([(p[a]-1)*K+(p[b]*9+o[q])*h+z[r]
                         for b in range(4) for q in range(9) for r in range(h)])
    perms=[(0,)+s for s in permutations((1,2,3))]
    canonical=[np.ix_(order(1,p),order(2,p)) for p in perms if p[1]==1]
    expanders=[np.ix_(order(1,p),np.concatenate([order(a,p) for a in (1,2,3)]))
               for p in ((0,1,2,3),(0,2,3,1),(0,3,1,2))]
    def expand(t):
        a=unpack(t)
        out=np.zeros((N,N),bool)
        for o in expanders: out[o]=a
        return out
    def transpose(t): return pack(expand(t).T[:K])
    cache={}
    names={}
    total=0
    for name,F in variants():
        for g,b,c,l,r,il,ir in profiles(F):
            total+=1
            q=np.zeros((4,4,H,H),bool)
            q[b,c,l*h+(il if h==3 else 0),r*h+(ir if h==3 else 0)]=True
            k=q.tobytes()
            if k not in cache:
                block=(J @ q @ D).transpose(0,2,1,3).reshape(K,K)
                T=np.zeros((K,N),bool)
                for o in canonical: T[o]=block
                cache[k]=pack(T)
            names.setdefault(cache[k],(name,g))
    hard=minimal(names)
    print("h,alphabet,distinct,minimal",h,total,len(names),len(hard),flush=True)
    rr=[rows(pack(expand(t)),N) for t in hard]
    @lru_cache(maxsize=180000)
    def move(j,x):
        r,y=rr[j],0
        while x:
            b=x&-x; y|=r[b.bit_length()-1]; x^=b
        return y
    def extend(t,j):
        return sum(move(j,x)<<(width*i) for i,x in enumerate(rows(t,K)))
    reps={t:(j,) for j,t in enumerate(hard)}
    def products(front):
        result={}
        for t in front:
            for j in range(len(hard)):
                u=extend(t,j)
                if u not in result: result[u]=reps[t]+(j,)
        for u,w in result.items(): reps.setdefault(u,w)
        return result
    two=minimal(products(hard))
    # A two-sector path starting at inner color 1 and ending elsewhere
    # necessarily uses all three inner colors, hence satisfies the unguarded hub.
    filtermask=sum((((1<<N)-1)^((1<<K)-1))<<(width*i) for i in range(K))
    prefix={t if h==1 else t&filtermask:t for t in two}
    prefs=minimal(prefix)
    print("minimal two-sector products, distinguished prefixes",len(two),len(prefs),flush=True)
    pool=list(hard)
    front=list(hard)
    for it in range(1,16):
        tr=[(transpose(t),t) for t in front]
        bad=next(((prefix[p],t) for p in prefs for u,t in tr if not (p&u)),None)
        print("suffix depth, pooled minima, new minima, all close:",it,len(pool),len(front),not bad,flush=True)
        if bad:
            w=reps[bad[0]]+reps[bad[1]]
            print("failed sufficient test, word:",[names[hard[j]] for j in w],flush=True)
            return
        if time.monotonic()-start>235:
            print("time cutoff before extending",flush=True);return
        ps=two if it==1 else products(front)
        # Entire semigroup of NONEMPTY suffixes: discard any product
        # containing an existing relation. Both multiplication and the
        # nonempty-diagonal test are monotone under containment.
        pool2=minimal(list(pool)+list(ps))
        front=list(set(pool2)-set(pool))
        pool=pool2
        if not front:
            print("CERTIFIED ALL CIRCUMFERENCES >=3, h =",h,
                  "final semigroup antichain size",len(pool),flush=True)
            return
    print("depth cutoff",flush=True)

experiment(1)
experiment(3)
```
