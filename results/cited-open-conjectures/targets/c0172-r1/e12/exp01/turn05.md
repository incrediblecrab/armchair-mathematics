```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import Counter, defaultdict
from random import Random
from fractions import Fraction
from pysat.solvers import Solver

# Recover the seven inconclusive joins, and also test all six identifications
# of each pair of triangular interfaces. A row selector fixes only an
# equality partition: the two terminal rings may use independent relabelings.
rng = Random(140411)
C = range(4)
P = list(permutations(range(3)))
ID = (0,1,2)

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
def triang(i,j):
    if j-i<2:
        return ((),)
    return tuple(L+R+((i,t,j),) for t in range(i+1,j)
                 for L in triang(i,t) for R in triang(t,j))

@lru_cache(None)
def caps(k):
    ff = triang(0,k-1)+(tuple((i,(i+1)%k,k) for i in range(k)),)
    ans = []
    for z,T in enumerate(ff):
        ids = tuple(j for j,w in enumerate(rows(k))
                    if (max(w)<3 if z==len(ff)-1 else
                        all(len({w[a],w[b],w[c]})==3 for a,b,c in T)))
        assert ids
        ans.append((T,ids,sum(1<<j for j in ids)))
    return tuple(ans)

def inspect(T,N):
    E = Counter()
    lk = [defaultdict(set) for _ in range(N)]
    if not T or len(set(tuple(sorted(f)) for f in T))!=len(T):
        return
    for f in T:
        if len(set(f))!=3:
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
    adv=[int((inside or 0<i<len(walk)-1) and
             walk[i-1]==walk[(i+1)%len(walk)]) for i in range(len(walk))]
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
    nb,rim=chk
    assert (rim=={0,1,2} if inside else bool(rim & set(range(off))))
    assert all(len(nb[u]&set(range(off)))==deg[u] for u in range(off))
    return (b,k,max(dep),tuple(deg),tuple(walk),tuple(adv),tuple(F)),nb

def x(v,c):
    return 4*v+c+1

def onehot(N):
    return [[x(v,c) for c in C] for v in range(N)]+[
        [-x(v,c),-x(v,d)] for v in range(N) for c,d in combinations(C,2)]

def demand(cnf,ns,d,gate=0):
    for bad in combinations(C,d-1):
        cnf.append(([-gate] if gate else [])+[x(v,c) for v in ns for c in C if c not in bad])

def selectors(cnf,off,k,start):
    ss=[]
    for j,w in enumerate(rows(k)):
        s=start+j
        ss.append(s)
        for a,b in combinations(range(k),2):
            for c in C:
                cnf.append([-s,-x(off+a,c),x(off+b,c) if w[a]==w[b] else -x(off+b,c)])
    return ss

def side_robust(g,nb):
    b,k=g[:2]
    off=3+b
    N=off+k
    cnf=onehot(N)
    gates=[4*N+1+i for i in range(3)]
    for u in range(off):
        demand(cnf,nb[u],3 if u<3 else min(3,len(nb[u])),gates[u] if u<3 else 0)
    ss=selectors(cnf,off,k,4*N+4)
    tab=[]
    with Solver(name='g3',bootstrap_with=cnf) as S:
        fixed=[x(u,u) for u in range(3)]
        for s in ss:
            ok=0
            for m in sorted(range(8),key=int.bit_count,reverse=True):
                if not (ok>>m&1) and S.solve(assumptions=fixed+[s]+[
                    gates[u] for u in range(3) if m>>u&1]):
                    ok |= sum(1<<t for t in range(8) if t&m==t)
            tab.append(ok)
    robust=0
    for _,rr,_ in caps(k):
        common=255
        for j in rr:
            common &= tab[j]
        robust |= common
    return robust

def relabel_complement(ro,pi):
    return sum(1<<(7-sum(1<<pi[u] for u in range(3) if m>>u&1))
               for m in range(8) if ro>>m&1)

data=[[],[]]
for orient in range(2):
    for b in (2,3,4,5):
        seen=set()
        for attempt in range(3000):
            if len(seen)>=60:
                break
            v=make(b,orient==0)
            if v is None:
                continue
            g,nb=v
            key=g[1],tuple(sorted(tuple(sorted(f)) for f in g[-1]))
            if key in seen:
                continue
            seen.add(key)
            r=side_robust(g,nb)
            data[orient].append((g,r,{pi:relabel_complement(r,pi) for pi in P}))
    print('reconstructed side',orient,len(data[orient]),flush=True)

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

def base(n,p,q,F,i,j):
    T=list(F)
    N=n+p+q
    for off,k,idx in ((n,p,i),(n+p,q,j)):
        faces=caps(k)[idx][0]
        T.extend(tuple(off+t if t<k else N for t in f) for f in faces)
        N+=int(any(k in f for f in faces))
    chk=inspect(T,N)
    assert chk is not None
    nb,rim=chk
    U=set(range(n))
    assert rim&U and sum(len(s&U) for s in nb[:n])==2*n
    M=[t for t,f in enumerate(T) if min(f)>=n]
    assert {v for t in M for v in T[t]}==set(range(n,N))
    return T,M,nb

def exact(n,p,q,F):
    _,_,nb=base(n,p,q,F,0,0)
    N=len(nb)
    cnf=onehot(N)
    for u in range(n):
        demand(cnf,nb[u],min(3,len(nb[u])))
    aa=selectors(cnf,n,p,4*N+1)
    bb=selectors(cnf,n+p,q,4*N+1+len(aa))
    J=[]
    JR=[]
    with Solver(name='g3',bootstrap_with=cnf) as S:
        for s in aa:
            unrestricted=rainbow=0
            for j,t in enumerate(bb):
                # If both tests fail, every relative terminal permutation
                # and every unrestricted map on U have been excluded.
                if S.solve(assumptions=[s,t,x(0,0),x(1,1),x(2,2)]):
                    rainbow |= 1<<j
                    unrestricted |= 1<<j
                elif S.solve(assumptions=[s,t,x(0,0)]):
                    unrestricted |= 1<<j
            J.append(unrestricted)
            JR.append(rainbow)
    return J,JR

def direct(n,p,q,F,i,j):
    T,M,nb=base(n,p,q,F,i,j)
    for t in M:
        z=len(nb)
        nb.append(set(T[t]))
        for v in T[t]:
            nb[v].add(z)
    cnf=onehot(len(nb))
    for ne in nb:
        demand(cnf,ne,min(3,len(ne)))
    with Solver(name='g4',bootstrap_with=cnf) as S:
        if not S.solve():
            return T,M,None
        model=set(S.get_model())
        w=[next(c for c in C if x(u,c) in model) for u in range(len(nb))]
    assert all(len({w[u] for u in ns})>=min(3,len(ns)) for ns in nb)
    return T,M,''.join(map(str,w))

def fct(J,p,q):
    for i,(_,a,_) in enumerate(caps(p)):
        common=(1<<len(rows(q)))-1
        for z in a:
            common &= J[z]
        for j,(_,_,b) in enumerate(caps(q)):
            if not (b & ~common):
                return 'rectangle',(i,j)
    nr=len(J)
    cnf=[[i+1 for i in a] for _,a,_ in caps(p)]
    cnf += [[nr+j+1 for j in b] for _,b,_ in caps(q)]
    cnf += [[-i-1,-nr-j-1] for i,m in enumerate(J) for j in range(len(rows(q))) if m>>j&1]
    with Solver(name='g3',bootstrap_with=cnf) as S:
        return ('inconclusive' if S.solve() else 'hitting_unsat'),None

stats=Counter()
orders=Counter()
unresolved=[]
for gi,ri,_ in data[0]:
    for go,ro,flip in data[1]:
        a,b=gi[0],go[0]
        n=3+a+b
        if n not in (8,9,10) or max(gi[2],go[2])<2:
            continue
        di,do=gi[3],go[3]
        for pi in P:
            ds=[di[pi[u]]+do[u]-2 for u in range(3)]+list(di[3:]+do[3:])
            D=sum(max(0,3-d) for d in ds)
            if D<n+2:
                continue
            orders[n]+=1
            stats['geometries']+=1
            if pi==ID:
                stats['identity_geometries']+=1
            if ri&flip[pi]:
                stats['uniform_rainbow_certificate']+=1
            else:
                unresolved.append((gi,go,pi,D))
                if pi==ID:
                    stats['old_seven']+=1
assert stats['identity_geometries']==21811 and stats['old_seven']==7
print('orders',dict(orders),'screen',dict(stats),'exact joins needed',len(unresolved),flush=True)

out=Counter()
identity=Counter()
first=None
hardest=None
for gi,go,pi,D in unresolved:
    n,p,q,F=assemble(gi,go,pi)
    J,R=exact(n,p,q,F)
    proof,rec=fct(J,p,q)
    rproof,rrec=fct(R,p,q)
    out[('arbitrary caps',proof)]+=1
    out[('rainbow arbitrary caps',rproof)]+=1
    if pi==ID:
        identity[proof,rproof]+=1
    out['orbit_pairs']+=len(J)*len(rows(q))
    out['joinable']+=sum(m.bit_count() for m in J)
    out['need_nonrainbow_cycle']+=sum((m&~r).bit_count() for m,r in zip(J,R))
    for i,(_,a,_) in enumerate(caps(p)):
        for j,(_,b,bmask) in enumerate(caps(q)):
            count=sum((J[z]&bmask).bit_count() for z in a)
            den=len(a)*len(b)
            out['concrete_assemblies']+=1
            if not count:
                T,M,w=direct(n,p,q,F,i,j)
                print('EMPTY JOIN',n,'bounded faces',T,'center indices',M,
                      'unrestricted expanded witness',w,flush=True)
                assert w is None
                raise SystemExit
            if not any(R[z]&bmask for z in a):
                out['concrete_assemblies_forcing_nonrainbow_cycle']+=1
            if hardest is None or count*hardest[1]<hardest[0]*den:
                hardest=count,den,gi,go,pi,D,i,j,rec
    if pi==ID and first is None:
        first=(gi[:-1],go[:-1],pi,D,p,q,J,R,rec,rrec)
print('fallback',dict(out),'original seven (unrestricted proof, rainbow proof)',dict(identity))
print('first original exception: side parameters, permutation, deficit, ring sizes, unrestricted & rainbow join bitmasks, rectangle indices',first)
if hardest:
    cnt,den,gi,go,pi,D,i,j,rec=hardest
    n,p,q,F=assemble(gi,go,pi)
    T,M,w=direct(n,p,q,F,i,j)
    print('sparsest concrete join',cnt,den,str(Fraction(cnt,den)),'n,D',n,D,
          'bounded faces',T,'center indices',M,'expanded witness',w)
```
