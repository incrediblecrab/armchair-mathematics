```python
from itertools import combinations as cb, combinations_with_replacement as cwr, product
from collections import Counter, defaultdict
from functools import lru_cache
from math import comb
from time import monotonic
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc

def bits(m):
    while m:
        z=m&-m
        yield z.bit_length()-1
        m^=z

def parts(n,k,lo=1):
    if k==0:
        if n==0:
            yield ()
        return
    for i in range(lo,n//k+1):
        for p in parts(n-i,k-1,i):
            yield (i,)+p

def profiles(d):
    if d==10:
        for q in range(7):
            yield 'star4',5,((0,1),(0,2),(0,3),(0,4)),(1,)*q+(0,)*(10-q)
        for q in range(5,11):
            for w in range(5,q+1):
                for p in parts(q,w):
                    yield 'empty',w,(),tuple(1<<j for j,f in enumerate(p) for _ in range(f))+(0,)*(10-q)
        return
    # q+2h >= 22. For a star with h>=3, every 2-cover contains its
    # center, so q<=18-h and at least q-9 rows hit the center.
    # A center-leaf repair needs h-1 core clique vertices; a center-row
    # repair needs h-1 core neighbors of that row, in addition to the
    # basic lower bound deg_host_core(a)>=|row(a)|.
    for h in range(3,10):
        for q in range(19-h):
            cap=q+h-11
            assert not (q<=2*cap and comb(h-1,2)<=cap and
                        q+max(0,q-9)*(h-3)<=2*cap)
    # h=2 star: q=18, so every row equals a 2-cover.
    for z in range(3,10):
        for a in range(10):
            for b in range(10-a):
                for c in range(b,10-a-b):
                    for p in parts(9-a-b-c,z):
                        r=(6,)*a+(3,)*b+(5,)*c+tuple(1|(1<<j) for j,f in enumerate(p,3) for _ in range(f))
                        yield 'star2',3+z,((0,1),(0,2)),r
    # Minimum cover number two: an isolate of F[W] could be in no
    # 2-cover and would be isolated in F. Relative to a padded cover
    # the outside vertices have only the types 01,10,11.
    seen=set()
    for e in (0,1):
        for f,g,h in product(range(10),repeat=3):
            if f>g or max(f,g)+h+e>9:
                continue
            w=2+f+g+h
            if w<6:
                continue
            we=tuple(([(0,1)] if e else [])+[(0,j) for j in range(2,2+f)]+
                     [(1,j) for j in range(2+f,2+f+g)]+
                     [(i,j) for j in range(2+f+g,w) for i in (0,1)])
            adj=[0]*w
            for i,j in we:
                adj[i]|=1<<j
                adj[j]|=1<<i
            if min(adj)==0 or max(i.bit_count() for i in adj)==len(we):
                continue
            C=[(i,j) for i,j in cb(range(w),2) if all(i in E or j in E for E in we)]
            def sig(ij):
                i,j=ij
                c=(1<<i)|(1<<j)
                v,y=adj[i]&~c,adj[j]&~c
                return (int(bool(adj[i]&(1<<j))),*sorted(((v&~y).bit_count(),(y&~v).bit_count())),(v&y).bit_count())
            k=min(map(sig,C))
            if k in seen:
                continue
            seen.add(k)
            opts=sorted({0,*((1<<i)|(1<<j) for i,j in C),*(1<<v for ij in C for v in ij)})
            for r in cwr(opts,9):
                if sum(i.bit_count() for i in r)+2*len(we)>=22:
                    yield 'cover2',w,we,r

@lru_cache(None)
def structure(w,we,t):
    adj=[0]*w
    for i,j in we:
        adj[i]|=1<<j
        adj[j]|=1<<i
    C=next(sum(1<<v for v in p) for p in cb(range(w),t) if all(i in p or j in p for i,j in we))
    independent=[]
    sub=C
    while True:
        bad=0
        for v in bits(sub):
            bad|=adj[v]
        if not sub&bad:
            independent.append(sub|(((1<<w)-1)&~(C|bad)))
        if not sub:
            break
        sub=(sub-1)&C
    @lru_cache(None)
    def alpha_after(blocked):
        return max((I&~blocked).bit_count() for I in independent)
    return adj,alpha_after

def scalar(d,w,we,r):
    s=w-(11-d)
    cap=comb(d+1,2)+sum(a.bit_count() for a in r)+len(we)-56
    low=[a.bit_count() for a in r]
    if sum(low)>2*cap:
        return
    adj,alpha=structure(w,we,11-d)
    if any(not 1<=v.bit_count()+sum(a>>j&1 for a in r)<=d for j,v in enumerate(adj)):
        return
    for a,row in enumerate(r):
        for j in bits(row):
            k=max(0,s-alpha(row|adj[j]))
            if k>sum(not (z>>j&1) for z in r) or comb(k+1,2)>cap:
                return
            low[a]=max(low[a],k)
    if sum(low)>2*cap:
        return
    for i,j in we:
        k=max(0,s-alpha(adj[i]|adj[j]))
        if k>=2 and (comb(k,2)>cap or k>sum(not z&((1<<i)|(1<<j)) for z in r)):
            return
    return cap,low

def clique_sat(d,w,we,r,cap,low):
    s=w-(11-d)
    adj,alpha=structure(w,we,11-d)
    pool=IDPool()
    b={p:pool.id() for p in cb(range(d),2)}
    B=[(m,tuple(bits(m))) for m in range(1<<d)]
    B.sort(key=lambda mi:len(mi[1]))
    data=[]
    for m,U in B:
        p=len(U)
        if comb(p,2)>cap+1:
            break
        blocked=0
        for a in U:
            blocked|=r[a]
        L=tuple(b[i,j] for i,j in cb(U,2))
        data.append((m,U,blocked,L))
    with Solver(name='cadical195') as sol:
        def card(lits,k,lower=False):
            if lower and k<=0 or not lower and k>=len(lits):
                return
            if lower and k>len(lits) or not lower and k<0:
                sol.add_clause([])
            else:
                f=CardEnc.atleast if lower else CardEnc.atmost
                sol.append_formula(f(lits=lits,bound=k,vpool=pool).clauses)
        card(list(b.values()),cap)
        for a in range(d):
            card([v for p,v in b.items() if a in p],low[a],True)
        conj={}
        # e is the repaired pair, with W labels shifted by d. The
        # clique must contain e; if it uses x it can use no A here.
        for i,j in ([(i+d,j+d) for i,j in we]+
                    [(a,j+d) for a,row in enumerate(r) for j in bits(row)]+list(b)):
            aa=[a for a in (i,j) if a<d]
            ww=[v-d for v in (i,j) if v>=d]
            am=sum(1<<a for a in aa)
            wm=sum(1<<v for v in ww)
            Wbad=wm
            for v in ww:
                Wbad|=adj[v]
            g=b.get((i,j))
            req=[]
            success=False
            minimal=[]
            for m,U,blocked,L in data:
                if m&am!=am or any((m&h)==h for h in minimal):
                    continue
                if any(r[a]&wm for a in U if a not in aa):
                    continue
                if len(U)+(not U)+len(ww)+alpha(blocked|Wbad)<s+2:
                    continue
                lits=tuple(l for l in L if l!=g)
                rem=cap-len(lits)
                if rem<0:
                    continue
                residues=[max(0,low[a]-(len(U)-1-int(bool(g and a in aa)) if m>>a&1 else 0)) for a in range(d)]
                if max(residues)>rem or sum(residues)>2*rem:
                    continue
                if not lits:
                    success=True
                    break
                minimal.append(m)
                if len(lits)==1:
                    req.append(lits[0])
                else:
                    if lits not in conj:
                        v=conj[lits]=pool.id()
                        for l in lits:
                            sol.add_clause([-v,l])
                    req.append(conj[lits])
            if not success:
                if g:
                    req.append(g)
                if not req:
                    return False
                sol.add_clause(req)
        return sol.solve()

start=monotonic()
for d in (10,9):
    raw=Counter()
    scalar_count=Counter()
    good=[]
    for label,w,we,r in profiles(d):
        raw[label]+=1
        v=scalar(d,w,we,r)
        if v is not None:
            good.append((label,w,we,r,*v))
            scalar_count[label,w]+=1
    print("d",d,"raw",dict(raw),"scalar survivors",dict(scalar_count),"total",len(good),
          "elapsed",round(monotonic()-start,1),flush=True)
    by=Counter()
    first=[]
    for k,(label,w,we,r,cap,low) in enumerate(good):
        if monotonic()-start>235:
            print("stopped before scalar survivor index",k,flush=True)
            break
        if clique_sat(d,w,we,r,cap,low):
            by[label,w]+=1
            if len(first)<8:
                first.append((k,label,w,we,r,cap))
        if (k+1)%2000==0:
            print("screened",k+1,"through",dict(by),"elapsed",round(monotonic()-start,1),flush=True)
    print("d",d,"full clique screen",dict(by),"first",first,"elapsed",round(monotonic()-start,1),flush=True)
```
