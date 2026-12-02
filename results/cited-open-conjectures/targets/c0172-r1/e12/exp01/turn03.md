```python
from itertools import combinations, permutations
from collections import Counter, defaultdict
from functools import lru_cache
from random import Random
from time import monotonic
from fractions import Fraction
from pysat.solvers import Solver

# Target deeper branches, not just leaves on cycle hubs. A positive advance
# site may subsequently be lengthened arbitrarily by subdividing its terminal
# edge: an auxiliary cap on the old ring lifts by adding ears on that edge.
rng = Random(140410)
C = range(4)
P = list(permutations(C))
trans = [bytes([sum(1<<s[c] for c in C if m>>c&1) for m in range(16)])
         for s in P]

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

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
def tri(a,b):
    if b-a<2:
        return ((),)
    return tuple(l+r+((a,i,b),) for i in range(a+1,b)
                 for l in tri(a,i) for r in tri(i,b))

@lru_cache(None)
def caps(k):
    out=[]
    fs=tri(0,k-1)+(tuple((i,(i+1)%k,k) for i in range(k)),)
    for j,f in enumerate(fs):
        ids=tuple(i for i,w in enumerate(rows(k)) if
                  (max(w)<3 if j==len(fs)-1 else
                   all(len({w[a],w[b],w[c]})==3 for a,b,c in f)))
        out.append((f,ids,sum(1<<i for i in ids)))
    return out

def make():
    n=rng.choice((8,9,10))
    h=rng.choice((3,3,4,4,5))
    W=[list(range(h)),[0]+list(range(h-1,0,-1))]
    deg=[2]*h
    depth=[0]*h
    for v in range(h,n):
        w=rng.choice(W)
        if rng.random()<.42:
            j=rng.choice([i for i,u in enumerate(w) if deg[u]==max(deg[x] for x in w)])
        else:
            j=rng.randrange(len(w))
        u=w[j]
        deg[u]+=1
        deg.append(1)
        depth.append(depth[u]+1)
        w[j+1:j+1]=[v,u]
    D=sum(max(0,3-d) for d in deg)
    if max(depth)<2 or D<n+2 or any(max(w)<h for w in W):
        return
    I,O=W
    paths=[]
    for i in range(len(O)):
        seen={O[i]}
        for t in range(1,len(O)):
            v=O[(i+t)%len(O)]
            if v in seen:
                break
            seen.add(v)
            paths.append((i,t))
    j,t=rng.choice(paths)
    X=[O[(j+t+a)%len(O)] for a in range(len(O)-t+1)]
    F=[]
    advances=[]
    ks=[]
    for w,closed in ((I,True),(X,False)):
        must={i for i,v in enumerate(w) if (closed or 0<i<len(w)-1)
              and w[i-1]==w[(i+1)%len(w)]}
        choices=[k for k in (4,4,5,5,6,6,7)
                 if len(must)<=k-(not closed)<=len(w)]
        if not choices:
            return
        k=rng.choice(choices)
        supp=must | set(rng.sample([i for i in range(len(w)) if i not in must],
                                   k-(not closed)-len(must)))
        off=n+sum(ks)
        z=0
        for i,u in enumerate(w):
            if i in supp:
                F.append((u,off+z%k,off+(z+1)%k))
                z+=1
            if closed or i<len(w)-1:
                F.append((u,w[(i+1)%len(w)],off+z%k))
        ks.append(k)
        advances.append(tuple(sorted(supp)))
    return n,h,D,max(depth),tuple(I),tuple(X),tuple(advances),tuple(ks),tuple(F)

def base(n,ks,F,inds):
    T=list(F)
    N=n+sum(ks)
    off=n
    for k,i in zip(ks,inds):
        cap=caps(k)[i][0]
        T.extend(tuple(off+x if x<k else N for x in f) for f in cap)
        N+=int(any(k in f for f in cap))
        off+=k
    return T,N

def inspect(T,N):
    E=Counter()
    lk=[defaultdict(set) for _ in range(N)]
    if len(set(tuple(sorted(f)) for f in T))!=len(T):
        return
    for f in T:
        if len(set(f))<3:
            return
        E.update(tuple(sorted(e)) for e in combinations(f,2))
        for i,u in enumerate(f):
            a,b=f[i-1],f[i-2]
            lk[u][a].add(b)
            lk[u][b].add(a)
    if N-len(E)+len(T)!=1 or max(E.values())>2:
        return
    def conn(g):
        if not g:
            return False
        done=set()
        todo=[next(iter(g))]
        while todo:
            u=todo.pop()
            if u not in done:
                done.add(u)
                todo.extend(g[u]-done)
        return len(done)==len(g)
    rim=defaultdict(set)
    for (a,b),m in E.items():
        if m==1:
            rim[a].add(b)
            rim[b].add(a)
    if not conn(rim) or any(len(s)!=2 for s in rim.values()):
        return
    for u,g in enumerate(lk):
        ds=[len(s) for s in g.values()]
        if not conn(g) or max(ds)>2 or ds.count(1)!=2*(u in rim):
            return
    return [set(g) for g in lk],set(rim)

@lru_cache(None)
def vars4(m):
    N=4**m
    allbits=(1<<N)-1
    V=[]
    for i in range(m):
        step=4**i
        unit=((1<<step)-1)*(allbits//((1<<(4*step))-1))
        V.append(tuple(unit<<(c*step) for c in C))
    return allbits,V

def exact_join(n,ks,nb):
    p,q=ks
    U=set(range(n))
    core=[ne&U for ne in nb[:n]]
    R=[u for u in range(n) if len(core[u])>1]
    L=[u for u in range(n) if len(core[u])==1]
    assert sum(map(len,core))==2*n and len(R)+len(L)==n
    m=len(R)
    idx={u:i for i,u in enumerate(R)}
    allbits,V=vars4(m)
    crit=[]
    for i,u in enumerate(R):
        nn=[idx[v] for v in core[u] if v in idx]
        assert nn
        d=min(3,len(nb[u]))-(len(core[u])-len(nn))
        if d>=2:
            sees=[]
            for c in C:
                b=0
                for j in nn:
                    b |= V[j][c]
                sees.append(b)
            ok=[]
            for mask in range(16):
                cand=allbits
                for bad in combinations(C,d-1):
                    if any(mask>>c&1 for c in C if c not in bad):
                        continue
                    good=0
                    for c in C:
                        if c not in bad:
                            good |= sees[c]
                    cand &= good
                ok.append(cand)
            crit.append((u,ok))
    aval=[[0]*16 for _ in R]
    for i in range(m):
        for mask in range(16):
            for c in C:
                if mask>>c&1:
                    aval[i][mask] |= V[i][c]
    offsets=(n,n+p)
    incident=[[[v-off for v in ne if off<=v<off+k] for ne in nb[:n]]
              for k,off in zip(ks,offsets)]
    assert all(not(incident[0][u] and incident[1][u]) for u in L)
    shared=[j for j,(u,ok) in enumerate(crit) if incident[0][u] and incident[1][u]]
    oks=[crit[j][1] for j in shared]
    def side(sideidx):
        k=ks[sideidx]
        T=incident[sideidx]
        memo={}
        out=[]
        for w in rows(k):
            masks=[sum(1<<c for c in {w[j] for j in t}) for t in T]
            dom=[15]*m
            for u in L:
                if not T[u]:
                    continue
                count=masks[u].bit_count()
                d=min(3,len(nb[u]))
                if count<d:
                    par=idx[next(iter(core[u]))]
                    dom[par] &= (15^masks[u] if count==d-1 else 0)
            raw=bytes(dom+[masks[u] for u,ok in crit])
            sigs={raw} if not sideidx else {raw.translate(t) for t in trans}
            orbit=set()
            for s in sigs:
                if s not in memo:
                    cand=allbits
                    for i in range(m):
                        cand &= aval[i][s[i]]
                    for j,(u,ok) in enumerate(crit):
                        if j not in shared and (T[u] or not incident[1-sideidx][u]):
                            cand &= ok[s[m+j]]
                    memo[s]=(cand,tuple(s[m+j] for j in shared))
                b,seen=memo[s]
                if b:
                    orbit.add((b,seen))
            out.append(frozenset(orbit))
        return out
    A,B=side(0),side(1)
    memo={}
    J=[]
    for aa in A:
        z=0
        for j,bb in enumerate(B):
            key=(aa,bb)
            if key not in memo:
                good=False
                for a,x in aa:
                    for b,y in bb:
                        cand=a&b
                        if cand:
                            for ok,l,r in zip(oks,x,y):
                                cand &= ok[l|r]
                        if cand:
                            good=True
                            break
                    if good:
                        break
                memo[key]=good
            if memo[key]:
                z |= 1<<j
        J.append(z)
    return J

def satclauses(nb,targets):
    def x(v,c):
        return 1+4*v+c
    cnf=[]
    for v in range(len(nb)):
        cnf.append([x(v,c) for c in C])
        cnf.extend([-x(v,a),-x(v,b)] for a,b in combinations(C,2))
    for v in targets:
        for bad in combinations(C,min(3,len(nb[v]))-1):
            cnf.append([x(u,c) for u in nb[v] for c in C if c not in bad])
    return cnf

def direct(n,ks,F,i,j):
    T,N=base(n,ks,F,(i,j))
    nb,rim=inspect(T,N)
    M=[t for t,f in enumerate(T) if min(f)>=n]
    assert {v for t in M for v in T[t]}==set(range(n,N))
    for z,t in enumerate(M,N):
        nb.append(set(T[t]))
        for u in T[t]:
            nb[u].add(z)
    with Solver(name='g3',bootstrap_with=satclauses(nb,range(len(nb)))) as s:
        if not s.solve():
            return T,M,None
        model=set(s.get_model())
        w=[next(c for c in C if 1+4*v+c in model) for v in range(len(nb))]
    assert all(len({w[u] for u in ns})>=min(3,len(ns)) for ns in nb)
    return T,M,''.join(map(str,w))

def sat_spot(n,ks,nb,J):
    p,q=ks
    with Solver(name='g3',bootstrap_with=satclauses(nb,range(n))) as s:
        for _ in range(8):
            i=rng.randrange(len(J))
            j=rng.randrange(len(rows(q)))
            a=[1+4*(n+t)+c for t,c in enumerate(rows(p)[i])]
            good=any(s.solve(assumptions=a+[1+4*(n+p+t)+perm[c]
                        for t,c in enumerate(rows(q)[j])]) for perm in P)
            assert good==bool(J[i]>>j&1)

stats=Counter()
byorder=Counter()
bydepth=Counter()
cert=Counter()
first_unres=None
first_norect=None
worst=None
seen=set()
t0=monotonic()
while stats['geometries']<1800 and monotonic()-t0<245:
    g=make()
    if g is None:
        continue
    n,h,D,depth,I,X,adv,ks,F=g
    key=(n,ks,tuple(sorted(tuple(sorted(f)) for f in F)))
    if key in seen:
        continue
    T,N=base(n,ks,F,(0,0))
    ck=inspect(T,N)
    if ck is None:
        continue
    nb,rim=ck
    assert rim & set(range(n))
    assert {v for f in T if min(f)>=n for v in f}==set(range(n,N))
    seen.add(key)
    p,q=ks
    J=exact_join(n,ks,nb)
    if stats['geometries']%70==0:
        sat_spot(n,ks,nb,J)
    stats['geometries']+=1
    byorder[n]+=1
    bydepth[depth]+=1
    stats['has_degree_two']+=int(any(len(ne)==2 for ne in nb[:n]))
    live=0
    for z in J:
        live |= z
    good=sum(z.bit_count() for z in J)
    cross=live.bit_count()*sum(bool(z) for z in J)-good
    stats.update(orbit_pairs=len(J)*len(rows(q)),joinable=good,
                 cross_bad=cross,has_cross=int(cross>0))
    AC,BC=caps(p),caps(q)
    full=(1<<len(rows(q)))-1
    rect=wheel=False
    for i,(_,ai,_) in enumerate(AC):
        common=full
        for z in ai:
            common &= J[z]
        for j,(_,bj,b) in enumerate(BC):
            if b & ~common==0:
                rect=True
                if i==len(AC)-1 and j==len(BC)-1:
                    wheel=True
            cnt=sum((J[z]&b).bit_count() for z in ai)
            den=len(ai)*len(bj)
            stats['concrete_assemblies']+=1
            if not cnt:
                T,M,w=direct(n,ks,F,i,j)
                print('EMPTY JOIN',g[:-1],i,j,'bounded faces',T,
                      'marked indices',M,'expanded unrestricted witness',w,flush=True)
                assert w is None
                raise SystemExit
            if worst is None or cnt*worst[1]<worst[0]*den:
                worst=cnt,den,g,i,j
    if rect:
        cert['two_wheels' if wheel else 'other_rectangle']+=1
    else:
        if first_norect is None:
            first_norect=g[:-1]
        a=len(J)
        cnf=[[z+1 for z in ai] for _,ai,_ in AC]
        cnf += [[a+z+1 for z in bj] for _,bj,_ in BC]
        cnf += [[-z-1,-a-y-1] for z,m in enumerate(J) for y in bits(m)]
        with Solver(name='g3',bootstrap_with=cnf) as s:
            if s.solve():
                cert['unresolved']+=1
                if first_unres is None:
                    first_unres=g[:-1]
            else:
                cert['hitting_unsat']+=1
print('orders',dict(byorder),'branch depths',dict(bydepth),'stats',dict(stats))
print('arbitrary-cap proofs',dict(cert),'first no rectangle',first_norect,
      'first unresolved',first_unres)
if worst:
    cnt,den,g,i,j=worst
    n,h,D,depth,I,X,adv,ks,F=g
    T,M,w=direct(n,ks,F,i,j)
    print('minimum',cnt,den,str(Fraction(cnt,den)),'params',g[:-1],
          'cap indices',i,j,'bounded faces',T,'center indices',M,'expanded witness',w)
```
