```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

@lru_cache(None)
def disks(b,i):
    if b==2:
        return ((),) if not i else ()
    out=[]
    for k in range(1,b-1):
        for j in range(i+1):
            for A in disks(k+1,j):
                a=tuple(tuple(x if x<=k else x+b-k-1 for x in t) for t in A)
                for B in disks(b-k,i-j):
                    c=tuple(tuple(x+k if x<b-k else x+k+j for x in t) for t in B)
                    out.append(a+c+((0,k,b-1),))
    if i:
        for A in disks(b+1,i-1):
            if not any(0 in t and b-1 in t for t in A):
                out.append(A+((0,b-1,b),))
    return tuple(out)

def edge(a,b):
    return (a,b) if a<b else (b,a)

def ef(F):
    E=defaultdict(list)
    for a,b,c in F:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            E[edge(u,v)].append(w)
    return E

def rooted(E,O):
    lab={v:i for i,v in enumerate(O)}
    found=set()
    Q=deque([(O[0],O[-1],-1)])
    while Q:
        a,b,old=Q.popleft()
        for c in E[edge(a,b)]:
            if c==old:
                continue
            if c not in lab:
                lab[c]=len(lab)
            t=tuple(sorted((lab[a],lab[b],lab[c])))
            if t not in found:
                found.add(t)
                Q.extend(((a,c,b),(c,b,a)))
    return tuple(sorted(found))

def cores(b,i):
    orders=[tuple((s+d*j)%b for j in range(b)) for d in (1,-1) for s in range(b)]
    seen=set()
    for F in disks(b,i):
        E=ef(F)
        key=rooted(E,orders[0])
        if key in seen:
            continue
        autos=[]
        for O in orders:
            k=rooted(E,O)
            seen.add(k)
            if k==key:
                autos.append(O)
        yield F,autos
    assert len(seen)==len(disks(b,i))

def paths(b,autos,Ls):
    seen=set()
    for L in Ls:
        for s in range(b):
            P=tuple((s+j)%b for j in range(L))
            if min(P,P[::-1]) not in seen:
                for O in autos:
                    q=tuple(O[x] for x in P)
                    seen.add(min(q,q[::-1]))
                yield P

@lru_cache(None)
def bits(f):
    U=(1<<(1<<f))-1
    return U,[U//((1<<(1<<j))+1)<<(1<<j) for j in range(f)]

def assembled(F,P,m,A=None):
    n=1+max(max(t) for t in F)
    colors=None if A is None else list(A)
    faces=[]
    def tip(t):
        nonlocal n
        a,b,c=t
        if colors is not None:
            assert len({colors[a],colors[b],colors[c]})==3
            colors.append(6-colors[a]-colors[b]-colors[c])
        faces.extend(((a,b,n),(b,c,n),(c,a,n)))
        n+=1
    for j,t in enumerate(F):
        if m>>j&1:
            tip(t)
        else:
            faces.append(t)
    w=n
    n+=1
    if colors is not None:
        colors.append(3)
    for a,b in zip(P,P[1:]):
        tip((a,b,w))
    N=[set() for _ in range(n)]
    for a,b,c in faces:
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    if colors is not None:
        assert all(len({colors[u] for u in ns})>=min(len(ns),3) for ns in N)
    return faces,N,w

def zero(b,F,P,m):
    faces,N,w=assembled(F,P,m)
    outer=[w]+[(P[-1]+j)%b for j in range(b-len(P)+2)]
    allfaces=faces+[outer]
    E=Counter(edge(a,b) for t in allfaces for a,b in zip(t,t[1:]+t[:1]))
    assert all(len(set(t))==len(t) for t in allfaces)
    assert set(E.values())=={2} and len(N)-len(E)+len(allfaces)==2
    # Certify each vertex link is a single cycle (with multiplicity for degree two).
    for v,ns in enumerate(N):
        link=defaultdict(list)
        for t in allfaces:
            if v in t:
                j=t.index(v); a=t[j-1]; d=t[(j+1)%len(t)]
                link[a].append(d); link[d].append(a)
        assert set(link)==ns and all(len(z)==2 for z in link.values())
        seen=set(); stack=[next(iter(ns))]
        while stack:
            a=stack.pop()
            if a not in seen:
                seen.add(a); stack.extend(link[a])
        assert seen==ns
    # Independent full-graph CNF: exact-one colors, exact seen-color indicators,
    # then forbid every set of too many absent colors. No fixed colors or fan reduction.
    n=len(N)
    with Solver(name='g3') as S:
        for v,ns in enumerate(N):
            X=[1+4*v+c for c in range(4)]
            S.add_clause(X)
            for x,y in combinations(X,2):
                S.add_clause([-x,-y])
            Y=[4*n+x for x in X]
            for c,y in enumerate(Y):
                z=[1+4*u+c for u in ns]
                S.add_clause([-y]+z)
                for x in z:
                    S.add_clause([y,-x])
            for yy in combinations(Y,5-min(3,len(ns))):
                S.add_clause(list(yy))
        sat=S.solve()
    print("CANDIDATE",b,F,P,m,"full_SAT",sat,"bounded",faces,"outer",outer,flush=True)
    assert not sat
    raise SystemExit

def run_core(b,F,autos,Ls):
    n=1+max(max(t) for t in F)
    f=len(F); U,B=bits(f)
    N=[set() for _ in range(n)]
    inc=[[] for _ in N]
    C=[]
    def x(v,c):
        return 1+4*v+c
    M=[1+4*n+j for j in range(f)]
    free=[1+4*n+f+v for v in range(n)]
    strict=1+5*n+f
    pe=[strict+1+j for j in range(b)]
    for v in range(n):
        X=[x(v,c) for c in range(4)]
        C.append(X)
        C.extend([-a,-d] for a,d in combinations(X,2))
    for j,t in enumerate(F):
        for v in t:
            inc[v].append(j)
        for a,d in combinations(t,2):
            N[a].add(d); N[d].add(a)
            C.extend([-M[j],-x(a,c),-x(d,c)] for c in range(4))
    for v in range(n):
        for cs in combinations(range(4),min(3,len(N[v]))-1):
            z=[free[v]]+[x(u,c) for u in N[v] for c in range(4) if c not in cs]
            C.extend([z+[M[j] for j in inc[v]],z+[-strict]])
        if v<b:
            C.append([-free[v],-x(v,3)])
            C.extend([-pe[v],-x(v,c),-x((v+1)%b,c)] for c in range(3))
    stats=Counter()
    with Solver(name='m22',bootstrap_with=C) as S:
        for P in paths(b,autos,Ls):
            off=[v for v in range(n) if v not in P]
            fixed=[free[v] if v in P else -free[v] for v in range(n)]
            fixed += [pe[v] for v in P[:-1]]+[x(P[0],0),x(P[1],1)]
            remaining=U; count=0
            # One rainbow-core witness can cover *all* markings if original
            # neighborhoods off P already satisfy their thresholds.
            universal=S.solve(assumptions=fixed+[strict]+M)
            while remaining:
                if universal:
                    m=(1<<f)-1
                else:
                    m=((remaining&-remaining).bit_length()-1 if count%2==0
                       else remaining.bit_length()-1)
                    if not S.solve(assumptions=fixed+[-strict]+[
                        y if m>>j&1 else -y for j,y in enumerate(M)]):
                        zero(b,F,P,m)
                model=set(S.get_model())
                A=[next(c for c in range(4) if x(v,c) in model) for v in range(n)]
                assembled(F,P,m,A)
                good=U
                for j,t in enumerate(F):
                    if len({A[u] for u in t})<3:
                        good &= ~B[j]
                for v in off:
                    if len({A[u] for u in N[v]})<min(3,len(N[v])):
                        hit=0
                        for j in inc[v]:
                            hit |= B[j]
                        good &= hit
                assert (good>>m)&1 and (not universal or good==U)
                remaining &= ~good
                count+=1
            stats['p']+=1; stats['m']+=1<<f; stats['u']+=int(universal)
            stats['w']+=count; stats['max']=max(stats['max'],count)
    return stats

def row(b,i,Ls):
    t=monotonic(); total=Counter(); k=mx=0
    for F,autos in cores(b,i):
        z=run_core(b,F,autos,Ls)
        total.update(z); k+=1; mx=max(mx,z['max'])
    print(b,i,tuple(Ls),"|",len(disks(b,i)),k,total['p'],total['m'],
          total['u'],total['w'],mx,round(monotonic()-t,2),flush=True)

print("b i path_lengths | rooted cores paths masks universal_paths verified_witnesses maxcover seconds",flush=True)
t0=monotonic()
jobs=[(b,10-b,list(range(4,b-1))) for b in range(10,5,-1)]
jobs += [(b,n-b,[k for k in range(2,b+1) if not 4<=k<=b-2])
         for n in range(3,11) for b in range(n,2,-1)]
for b,i,Ls in jobs:
    if monotonic()-t0>225:
        print("Stopped between completed rows.",flush=True)
        break
    row(b,i,Ls)
```
