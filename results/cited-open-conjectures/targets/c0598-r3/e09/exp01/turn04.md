```python
from itertools import combinations
from functools import lru_cache
from collections import Counter, defaultdict
from time import monotonic
from hashlib import sha256
import numpy as np

def bits(x):
    while x:
        b=x&-x
        yield b.bit_length()-1
        x-=b

def add(A,m):
    return tuple(a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A))+(m,)

def p6(A):
    def go(v,rest,k):
        if k==6: return True
        tail=rest&~A[v]&~(1<<v)
        return any(go(w,tail,k+1) for w in bits(A[v]&rest))
    f=(1<<len(A))-1
    return any(go(i,f^(1<<i),1) for i in range(len(A)))

H=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
rows=[m for m in range(1,64) if not p6(add(H,m))]
r=6+len(rows); full=(1<<r)-1; rowset=full^63
F=list(H)+rows[:]; B=F[:]
for j,m in enumerate(rows,6):
    for i in bits(m):
        F[i]|=1<<j; B[i]|=1<<j
for i,j in combinations(range(6,r),2):
    x,y=rows[i-6],rows[j-6]
    no=p6(add(add(H,x),y))
    yes=not p6(add(add(H,x),y|64))
    assert not no or yes
    if no: F[i]|=1<<j; F[j]|=1<<i
    if yes: B[i]|=1<<j; B[j]|=1<<i
assert all(not p6(add(add(H,x),x)) for x in rows)
perms=[]
for s in (-1,1):
    for b in range(6):
        perms.append(tuple(1<<(6+rows.index(sum(1<<((s*i+b)%6) for i in bits(m)))) for m in rows))
@lru_cache(None)
def canon(t):
    inds=tuple(i-6 for i in bits(t))
    return min(sum(g[i] for i in inds) for g in perms)

def tables(N):
    tabs=[]
    for base in range(0,r,8):
        tab=[0]*256
        for z in range(1,256):
            b=z&-z; i=base+b.bit_length()-1
            tab[z]=tab[z^b]|(N[i] if i<r else 0)
        tabs.append(np.array(tab,dtype=np.uint64))
    return tabs

def make(t,n,d):
    fixed=t|63
    if t.bit_count()>n-6: return None
    ids=tuple(bits(fixed))
    loads=[(z&fixed).bit_count() for z in F]
    if any(loads[i]>d for i in ids): return None
    blocked=0
    for i in ids:
        if loads[i]==d: blocked|=F[i]
    u=fixed
    if t.bit_count()<n-6:
        u|=sum(1<<i for i in bits(rowset&~fixed&~blocked) if loads[i]<=d)
    # Pairwise possible robber edges must allow simultaneous existence of
    # their endpoints, including all forced incidences with the known set.
    N=[(B[i]|1<<i)&u for i in range(r)]
    tight=sum(1<<i for i in ids if loads[i]==d-1)
    for i,j in combinations(bits(u&rowset),2):
        bad=False
        if not (fixed>>i&1 or fixed>>j&1):
            bad=(t.bit_count()+2>n-6 or bool(F[i]&F[j]&tight))
        if not (fixed>>j&1 and F[i]>>j&1) and loads[i]>=d: bad=True
        if not (fixed>>i&1 and F[j]>>i&1) and loads[j]>=d: bad=True
        if bad:
            N[i]&=~(1<<j); N[j]&=~(1<<i)
    # Capturing a representative is not assumed to capture its whole type.
    # But when a second copy cannot coexist, it really is a singleton.
    unique=sum(1<<i for i in bits(t)
               if t.bit_count()==n-6 or bool(F[i]&sum(1<<j for j in ids if loads[j]==d)))
    take=[F[i]|((1<<i) if i<6 or unique>>i&1 else 0) for i in ids]
    M=[[j for j,v in enumerate(ids) if v==i or F[i]>>v&1] for i in ids]
    return ids,u,N,take,M

def kernel(ctx,u):
    ids,_,N,take,M=ctx
    safe=np.array([u&~z for z in take],dtype=np.uint64)
    S=safe[:,None,None]&safe[None,:,None]&safe[None,None,:]
    if not S.all(): return True,0,S
    tabs=tables(N)
    rd=0
    while True:
        U=tabs[0][S&255]
        for j,tab in enumerate(tabs[1:],1): U|=tab[(S>>(8*j))&255]
        for j in range(3):
            X=U.swapaxes(0,j)
            U=np.stack([np.bitwise_and.reduce(X[ds],axis=0) for ds in M]).swapaxes(0,j)
        T=S&U
        if np.array_equal(T,S): return False,rd,T
        rd+=1
        if not T.all(): return True,rd,T
        S=T

def trace(t):
    return tuple(rows[i-6] for i in bits(t))

def explore(n,d,seconds,maxnodes):
    start=monotonic(); layer={0}; seen=set(); hard=[]; reasons=Counter()
    digest=sha256(); unfinished=False
    def record(*z): digest.update((repr(z)+'\n').encode())
    while layer:
        nxt=set(); ledger=Counter(); missing=0; samples={}
        for t in sorted(layer):
            if monotonic()-start>=seconds or len(seen)>=maxnodes:
                unfinished=True; missing=len(layer)-sum(ledger.values()); break
            seen.add(t)
            ctx=make(t,n,d)
            if ctx is None:
                ledger['degree or order']+=1; record(t,'capacity'); continue
            ids,u,N,take,M=ctx
            win,rd,S=kernel(ctx,u)
            if win:
                ledger['guard win']+=1; record(t,'win',rd); continue
            fixed=t|63
            cand={int(z) for z in np.unique(S) if not int(z)&fixed}
            if cand:
                clause=min(cand,key=lambda q:(q.bit_count(),q))
                mode='initial'
            else:
                win0,_,_=kernel(ctx,fixed)
                if not win0:
                    hard.append(t); ledger['support survives relaxation']+=1
                    record(t,'hard')
                    continue
                # With only mandatory traces available the guard wins.
                # Grow that robber alphabet while retaining the win. At
                # least one trace outside the final alphabet is necessary.
                w=fixed
                def grow(q):
                    nonlocal w
                    if not q: return
                    if kernel(ctx,w|q)[0]:
                        w|=q; return
                    if q.bit_count()>1:
                        L=list(bits(q)); half=sum(1<<i for i in L[:len(L)//2])
                        grow(half); grow(q^half)
                grow(u&~fixed)
                clause=u&~w; mode='switch'
                assert clause
            ledger['branch '+mode]+=1
            reasons[mode,clause.bit_count()]+=1
            samples.setdefault(mode,(trace(t),trace(clause)))
            record(t,mode,clause)
            for i in bits(clause): nxt.add(canon(t|(1<<i)))
        print("n<=, Delta<=, depth",n,d,next(iter(layer)).bit_count(),
              "input",len(layer),"ledger",dict(ledger),"next",len(nxt),
              "unprocessed",missing,"first branch",samples,
              "time",round(monotonic()-start,1),flush=True)
        if unfinished: break
        layer=nxt
    print("C6 search",n,d,"nodes",len(seen),"frontier exhausted",not unfinished,
          "hard supports",len(hard),"smallest",sorted((trace(t) for t in hard),key=lambda q:(len(q),q))[:8],
          "branch sizes",sorted(reasons.items()),"ledger sha256",digest.hexdigest(),flush=True)
    return unfinished,hard

limited,hard=explore(24,13,170,35000)
if not limited:
    explore(10**4,10**4,55,12000)

# Independent biclique replay: capacity for a marked anchor with an exact
# graph on each side. Count *all* unlabeled internal patterns through side
# order seven, allowing all within-side edges. Do not forbid induced C6.
import networkx as nx
atlas=defaultdict(list)
for g in nx.graph_atlas_g():
    if len(g):
        A=tuple(sum(1<<j for j in g[i]) for i in range(len(g)))
        atlas[len(g)].append(A)
def join(A,Bb):
    a,b=len(A),len(Bb)
    return tuple(m|(((1<<b)-1)<<a) for m in A)+tuple((m<<a)|((1<<a)-1) for m in Bb)
for n in (22,23,24):
    for d in (5,6):
        ledger=Counter(); counts=Counter()
        for a in range(1,d+1):
            for b in range(a,d+1):
                if (d+1)*(a+b)-2*a*b<n: continue
                for i,A in enumerate(atlas[a]):
                    for j,Bb in enumerate(atlas[b]):
                        if a==b and j<i: continue
                        hh=join(A,Bb); cap=tuple(d-m.bit_count() for m in hh)
                        if min(cap)<0 or sum(cap)<n-a-b: continue
                        # In a join, an induced path of order >=4 must be
                        # contained in one side.
                        if p6(A) or p6(Bb): continue
                        counts[a,b]+=1
                        # A positive-capacity anchor vertex is the only kind
                        # that might dominate an exterior vertex. If <=3
                        # such vertices cover the anchor too, 3 cops win.
                        active=sum(1<<i for i,c in enumerate(cap) if c)
                        free=3-active.bit_count()
                        if free>=0:
                            covered=active
                            for v in bits(active): covered|=hh[v]
                            residual=((1<<len(hh))-1)&~covered
                            if any(all(any(v==z or hh[v]>>z&1 for v in extra) for z in bits(residual))
                                   for extra in combinations(range(len(hh)),min(free,len(hh)))):
                                ledger['three anchor dominators']+=1; continue
                        ledger['open']+=1
        print("independent side-pattern census",n,d,"by anchor",sorted(counts.items()),
              "ledger",dict(ledger),flush=True)
```
