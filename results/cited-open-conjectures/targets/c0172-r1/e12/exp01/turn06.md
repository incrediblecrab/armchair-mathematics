```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from pysat.solvers import Solver

# Replace the polygon/wheel auxiliary-cap library by exhaustive proper-color
# tables for triangulated disks with the same labeled rim and <=2 interiors.
# First reconstruct exactly the 32 geometries for which the old test failed.

C = range(4)
rng = Random(140411)
PI = list(permutations(range(3)))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def canon(w):
    d = {}
    return tuple(d.setdefault(x,len(d)) for x in w)

@lru_cache(None)
def rows(k):
    def go(w):
        if len(w)==k:
            if w[-1]:
                yield w
        else:
            for c in range(min(4,max(w)+2)):
                if c!=w[-1]:
                    yield from go(w+(c,))
    return tuple(go((0,)))

@lru_cache(None)
def rid(k):
    return {w:i for i,w in enumerate(rows(k))}

@lru_cache(None)
def tri(a,b):
    if b-a<2:
        return ((),)
    return tuple(L+R+((a,i,b),) for i in range(a+1,b)
                 for L in tri(a,i) for R in tri(i,b))

@lru_cache(None)
def oldcaps(k):
    out=[]
    for T in tri(0,k-1):
        out.append(sum(1<<j for j,w in enumerate(rows(k))
                       if all(len({w[a],w[b],w[c]})==3 for a,b,c in T)))
    out.append(sum(1<<j for j,w in enumerate(rows(k)) if max(w)<3))
    return out

def inspect(T,N):
    E=Counter()
    lk=[defaultdict(set) for _ in range(N)]
    if not T or len(set(tuple(sorted(f)) for f in T))!=len(T):
        return
    for f in T:
        if len(set(f))<3:
            return
        E.update(tuple(sorted(e)) for e in combinations(f,2))
        for i,u in enumerate(f):
            v,w=f[i-1],f[i-2]
            lk[u][v].add(w)
            lk[u][w].add(v)
    if max(E.values())>2 or N-len(E)+len(T)!=1:
        return
    def conn(g):
        if not g:
            return False
        seen,todo=set(),[next(iter(g))]
        while todo:
            u=todo.pop()
            if u not in seen:
                seen.add(u)
                todo.extend(g[u]-seen)
        return len(seen)==len(g)
    rim=defaultdict(set)
    for (u,v),m in E.items():
        if m==1:
            rim[u].add(v)
            rim[v].add(u)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(lk):
        ds=[len(s) for s in g.values()]
        if not conn(g) or max(ds)>2 or ds.count(1)!=2*(u in rim):
            return
    return [set(g) for g in lk],set(rim)

def make(b,inside):
    off=3+b
    walk=[0,1,2] if inside else [0,2,1]
    deg=[2]*3
    dep=[0]*3
    for v in range(3,off):
        pref=rng.random()
        ix=list(range(len(walk)))
        if pref<.35:
            ix=[i for i in ix if deg[walk[i]]==max(deg[x] for x in walk)]
        elif pref<.55 and v>3:
            ix=[i for i in ix if walk[i]>=3]
        j=rng.choice(ix)
        u=walk[j]
        deg[u]+=1
        deg.append(1)
        dep.append(dep[u]+1)
        walk[j+1:j+1]=[v,u]
    if not inside:
        paths=[]
        for j in range(len(walk)):
            vis={walk[j]}
            for t in range(1,len(walk)):
                v=walk[(j+t)%len(walk)]
                if v in vis:
                    break
                vis.add(v)
                paths.append((j,t))
        j,t=rng.choice(paths)
        walk=[walk[(j+t+i)%len(walk)] for i in range(len(walk)-t+1)]
    k=rng.choice((3,4,4,5,5,6))
    adv=[int((inside or 0<i<len(walk)-1) and walk[i-1]==walk[(i+1)%len(walk)])
         for i in range(len(walk))]
    rem=k-(not inside)-sum(adv)
    if rem<0:
        return
    for _ in range(rem):
        adv[rng.randrange(len(adv))]+=1
    F=[]
    t=0
    for i,u in enumerate(walk):
        for _ in range(adv[i]):
            F.append((u,off+t%k,off+(t+1)%k))
            t+=1
        if inside or i+1<len(walk):
            F.append((u,walk[(i+1)%len(walk)],off+t%k))
    T=F+[(off,off+i,off+i+1) for i in range(1,k-1)]
    if not inside:
        T.append((0,1,2))
    chk=inspect(T,off+k)
    if chk is None:
        return
    return (b,k,max(dep),tuple(deg),tuple(walk),tuple(adv),tuple(F)),chk[0]

def x(u,c):
    return 4*u+c+1

def init(N):
    return [[x(v,c) for c in C] for v in range(N)]+[
        [-x(v,c),-x(v,d)] for v in range(N) for c,d in combinations(C,2)]

def demand(cnf,nb,d,gate=0):
    for bad in combinations(C,d-1):
        cnf.append(([-gate] if gate else [])+[x(v,c) for v in nb for c in C if c not in bad])

def sels(cnf,off,k,start):
    ss=[]
    for j,w in enumerate(rows(k)):
        s=start+j
        ss.append(s)
        for a,b in combinations(range(k),2):
            for c in C:
                cnf.append([-s,-x(off+a,c),x(off+b,c) if w[a]==w[b] else -x(off+b,c)])
    return ss

def robust(g,nb):
    b,k=g[:2]
    off=3+b
    N=off+k
    cnf=init(N)
    gates=[4*N+1+i for i in range(3)]
    for v in range(off):
        demand(cnf,nb[v],3 if v<3 else min(3,len(nb[v])),gates[v] if v<3 else 0)
    ss=sels(cnf,off,k,4*N+4)
    tab=[]
    with Solver(name='g3',bootstrap_with=cnf) as S:
        for s in ss:
            ok=0
            for m in sorted(range(8),key=int.bit_count,reverse=True):
                if not(ok>>m&1) and S.solve(assumptions=[
                    x(0,0),x(1,1),x(2,2),s]+[gates[u] for u in bits(m)]):
                    ok |= sum(1<<z for z in range(8) if z&m==z)
            tab.append(ok)
    r=0
    for cap in oldcaps(k):
        common=255
        for z in bits(cap):
            common &= tab[z]
        r |= common
    return r

data=[[],[]]
for orient in range(2):
    for b in (2,3,4,5):
        seen=set()
        for attempt in range(3000):
            if len(seen)==60:
                break
            v=make(b,orient==0)
            if v is None:
                continue
            g,nb=v
            key=g[1],tuple(sorted(tuple(sorted(f)) for f in g[-1]))
            if key in seen:
                continue
            seen.add(key)
            r=robust(g,nb)
            flip={pi:sum(1<<(7-sum(1<<pi[u] for u in bits(m))) for m in bits(r))
                  for pi in PI}
            data[orient].append((g,r,flip))

exceptions=[]
for gi,ri,_ in data[0]:
    for go,ro,flip in data[1]:
        n=3+gi[0]+go[0]
        if n not in (8,9,10) or max(gi[2],go[2])<2:
            continue
        di,do=gi[3],go[3]
        for pi in PI:
            if ri&flip[pi]:
                continue
            D=sum(max(0,3-d) for d in
                  tuple(di[pi[u]]+do[u]-2 for u in range(3))+di[3:]+do[3:])
            if D>=n+2:
                exceptions.append((gi,go,pi,D))
assert len(exceptions)==32
print('reconstructed exceptions',len(exceptions),flush=True)

# Root-edge triangle decomposition. A boundary third vertex splits the disk;
# an interior third vertex is exposed by peeling the root triangle. Retain
# boundary chords as well as color tables, since peeling forbids an existing
# copy of the edge to be added back. Labels 0..k-1 are the cyclic boundary.
@lru_cache(None)
def disks(k,m):
    if k==2:
        return ((1,()),) if m==0 else ()
    pool={}
    def add(mask,F):
        assert mask
        chords=frozenset((a,b) for f in F for a,b in combinations(sorted(f),2)
                         if b<k and b-a!=1 and (a,b)!=(0,k-1))
        pool.setdefault((mask,chords),F)
    for i in range(1,k-1):
        l,r=i+1,k-i
        mp=[]
        for j,w in enumerate(rows(k)):
            if w[0]!=w[i]!=w[-1]:
                mp.append((j,rid(l)[canon(w[:i+1])],rid(r)[canon(w[i:])]))
        for ml in range(m+1):
            left=disks(l,ml)
            right=disks(r,m-ml)
            if not left or not right:
                continue
            L=[(sum(1<<j for j,a,b in mp if mask>>a&1),
                tuple(tuple(v if v<l else k+v-l for v in f) for f in F))
               for mask,F in left]
            R=[(sum(1<<j for j,a,b in mp if mask>>b&1),
                tuple(tuple(i+v if v<r else k+ml+v-r for v in f) for f in F))
               for mask,F in right]
            for a,F in L:
                for b,G in R:
                    add(a&b,F+G+((0,i,k-1),))
    if m:
        proj=[(1<<rid(k)[w[:-1]]) if w[0]!=w[k-1] else 0 for w in rows(k+1)]
        for mask,F in disks(k+1,m-1):
            if any(0 in f and k-1 in f for f in F):
                continue
            im=0
            for z in bits(mask):
                im |= proj[z]
            add(im,F+((0,k-1,k),))
    return tuple((mask,F) for (mask,ch),F in pool.items())

@lru_cache(None)
def catalog(k):
    best={}
    for m in range(3):
        for mask,F in disks(k,m):
            best.setdefault(mask,(m,F))
    assert set(oldcaps(k))<=set(best)
    # Independently enumerate the interior colors of each representative;
    # neither the disk recurrence nor its terminal-table projection is reused.
    from itertools import product
    for mask,(m,F) in best.items():
        nb,rim=inspect(F,k+m)
        assert rim==set(range(k))
        E=[(a,b) for a in range(k+m) for b in nb[a] if a<b]
        ck=0
        for j,w in enumerate(rows(k)):
            for colors in product(C,repeat=m):
                z=w+colors
                if all(z[a]!=z[b] for a,b in E):
                    ck |= 1<<j
                    break
        assert ck==mask
    return best

def assemble(gi,go,pi):
    a,p=gi[:2]
    b,q=go[:2]
    n=3+a+b
    def im(v):
        return v if v<3+a else n+v-3-a
    def om(v):
        if v<3:
            return pi[v]
        return a+v if v<3+b else n+p+v-3-b
    F=[tuple(im(v) for v in f) for f in gi[-1]]+[tuple(om(v) for v in f) for f in go[-1]]
    return n,p,q,F

def base(n,p,q,F,ac,bc):
    T=list(F)
    N=n+p+q
    for off,k,(m,ff) in ((n,p,ac),(n+p,q,bc)):
        T.extend(tuple(off+t if t<k else N+t-k for t in f) for f in ff)
        N+=m
    nb,rim=inspect(T,N)
    M=[j for j,f in enumerate(T) if min(f)>=n]
    assert rim&set(range(n)) and {v for j in M for v in T[j]}==set(range(n,N))
    return T,M,nb

def exact(n,p,q,F):
    _,_,nb=base(n,p,q,F,(0,tri(0,p-1)[0]),(0,tri(0,q-1)[0]))
    N=len(nb)
    cnf=init(N)
    for u in range(n):
        demand(cnf,nb[u],min(3,len(nb[u])))
    aa=sels(cnf,n,p,4*N+1)
    bb=sels(cnf,n+p,q,4*N+1+len(aa))
    with Solver(name='g3',bootstrap_with=cnf) as S:
        return tuple(sum(1<<j for j,t in enumerate(bb)
                         if S.solve(assumptions=[s,t,x(0,0)])) for s in aa)

def direct(n,p,q,F,ac,bc):
    T,M,nb=base(n,p,q,F,ac,bc)
    for j in M:
        z=len(nb)
        nb.append(set(T[j]))
        for u in T[j]:
            nb[u].add(z)
    cnf=init(len(nb))
    for ne in nb:
        demand(cnf,ne,min(3,len(ne)))
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve():
            return T,M,None
        model=set(S.get_model())
        w=[next(c for c in C if x(u,c) in model) for u in range(len(nb))]
    assert all(len({w[v] for v in ne})>=min(3,len(ne)) for ne in nb)
    return T,M,''.join(map(str,w))

needed=sorted({g[1] for gi,go,pi,D in exceptions for g in (gi,go)})
for k in needed:
    print('rim',k,'distinct labeled-boundary tables by minimum interiors',
          dict(Counter(m for m,F in catalog(k).values())),flush=True)

stats=Counter()
costs=Counter()
types=Counter()
first=None
unresolved=None
for gi,go,pi,D in exceptions:
    n,p,q,F=assemble(gi,go,pi)
    J=exact(n,p,q,F)
    types[p,q,J]+=1
    A,B=catalog(p),catalog(q)
    rect=None
    for a,(ma,FA) in A.items():
        common=(1<<len(rows(q)))-1
        union=0
        for i in bits(a):
            common &= J[i]
            union |= J[i]
        for b,(mb,FB) in B.items():
            stats['concrete_table_pairs']+=1
            if not (union&b):
                T,M,w=direct(n,p,q,F,(ma,FA),(mb,FB))
                print('EMPTY JOIN',n,D,'bounded faces',T,'center indices',M,
                      'independent expanded unrestricted witness',w,flush=True)
                assert w is None
                raise SystemExit
            if not (b&~common):
                score=(ma+mb,max(ma,mb),a.bit_count()*b.bit_count(),a,b)
                if rect is None or score<rect:
                    rect=score
    if rect is not None:
        stats['arbitrary_fillings_rectangle']+=1
        cost,_,_,a,b=rect
        costs[cost]+=1
        if first is None:
            first=(gi[:-1],go[:-1],pi,D,p,q,J,
                   A[a],tuple(rows(p)[i] for i in bits(a)),
                   B[b],tuple(rows(q)[j] for j in bits(b)))
    else:
        nr=len(J)
        cnf=[[i+1 for i in bits(a)] for a in A]
        cnf += [[nr+j+1 for j in bits(b)] for b in B]
        cnf += [[-i-1,-nr-j-1] for i,z in enumerate(J) for j in bits(z)]
        with Solver(name='g3',bootstrap_with=cnf) as S:
            if not S.solve():
                stats['arbitrary_fillings_hitting_unsat']+=1
            else:
                stats['still_unresolved']+=1
                if unresolved is None:
                    model=set(S.get_model())
                    unresolved=(gi[:-1],go[:-1],pi,D,p,q,J,
                                tuple(i for i in range(nr) if i+1 in model),
                                tuple(j for j in range(len(rows(q))) if nr+j+1 in model))
print('distinct exact join tables',len(types),'multiplicities',sorted(types.values()))
print('results',dict(stats),'minimum combined auxiliary interior cost',dict(costs))
print('first rectangle: side descriptors, identification, deficit, ring sizes, J, auxiliary faces and proper rows',first)
print('first unresolved with selected hitting-set row indices',unresolved)
```
