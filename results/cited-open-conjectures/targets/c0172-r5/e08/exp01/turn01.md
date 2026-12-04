```python
import tempfile
from pathlib import Path

src = r'''
from collections import defaultdict, deque, Counter
from functools import lru_cache
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

def edge(u,v):
    return (u,v) if u<v else (v,u)

@lru_cache(None)
def disks(b,i):
    # Boundary 0,...,b-1; peel the unique triangle on edge (0,b-1).
    if b==2:
        return ((),) if i==0 else ()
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

def edgefaces(F):
    E=defaultdict(list)
    for a,b,c in F:
        for u,v,t in ((a,b,c),(b,c,a),(c,a,b)):
            E[edge(u,v)].append(t)
    return E

def rooted(E,order):
    # Canonical interior labels from ordered dual traversal.
    lab={v:i for i,v in enumerate(order)}
    Q=deque([(order[0],order[-1],-1)])
    found=set()
    while Q:
        u,v,prev=Q.popleft()
        for t in E[edge(u,v)]:
            if t==prev:
                continue
            if t not in lab:
                lab[t]=len(lab)
            tri=tuple(sorted((lab[u],lab[v],lab[t])))
            if tri not in found:
                found.add(tri)
                Q.extend(((u,t,v),(t,v,u)))
    return tuple(sorted(found))

def cores(b,i):
    orders=[tuple((s+d*j)%b for j in range(b)) for d in (1,-1) for s in range(b)]
    seen=set()
    for F in disks(b,i):
        E=edgefaces(F)
        key=rooted(E,orders[0])
        if key in seen:
            continue
        autos=[]
        for order in orders:
            k=rooted(E,order)
            seen.add(k)
            if k==key:
                autos.append(order)
        assert len(key)==b+2*i-2
        yield F,autos
    assert len(seen)==len(disks(b,i))

def paths(b,autos,lengths):
    used=set()
    for L in lengths:
        for s in range(b):
            p=tuple((s+j)%b for j in range(L))
            if min(p,p[::-1]) in used:
                continue
            for aut in autos:
                q=tuple(aut[x] for x in p)
                used.add(min(q,q[::-1]))
            yield p

@lru_cache(None)
def maskbits(f):
    U=(1<<(1<<f))-1
    return U,tuple((U//((1<<(1<<j))+1))<<(1<<j) for j in range(f))

def verify(F,P,A,m):
    col=list(A)
    faces=[]
    def tip(a,b,c):
        assert len({col[a],col[b],col[c]})==3
        z=len(col)
        col.append(6-col[a]-col[b]-col[c])
        faces.extend(((a,b,z),(b,c,z),(c,a,z)))
    for j,(a,b,c) in enumerate(F):
        if (m>>j)&1:
            tip(a,b,c)
        else:
            faces.append((a,b,c))
    w=len(col)
    col.append(3)
    for a,b in zip(P,P[1:]):
        tip(w,a,b)
    N=[set() for _ in col]
    for a,b,c in faces:
        N[a].update((b,c)); N[b].update((a,c)); N[c].update((a,b))
    assert all(len({col[u] for u in ns})>=min(3,len(ns)) for ns in N)

def cover(F,P):
    n=1+max(max(t) for t in F)
    f=len(F)
    U,B=maskbits(f)
    N=[set() for _ in range(n)]
    inc=[[] for _ in N]
    C=[]
    def x(v,c):
        return 1+4*v+c
    def mark(j):
        return 1+4*n+j
    for v in range(n):
        C.append([x(v,c) for c in range(4)])
        C.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
    for j,t in enumerate(F):
        for v in t:
            inc[v].append(j)
        for u,v in combinations(t,2):
            N[u].add(v); N[v].add(u)
            C.extend([-mark(j),-x(u,c),-x(v,c)] for c in range(4))
    off=sorted(set(range(n))-set(P))
    for v in off:
        for S in combinations(range(4),min(3,len(N[v]))-1):
            C.append([mark(j) for j in inc[v]]+
                     [x(u,c) for u in N[v] for c in range(4) if c not in S])
    C.extend([[-x(v,3)] for v in P])
    for u,v in zip(P,P[1:]):
        C.extend([-x(u,c),-x(v,c)] for c in range(3))
    C.extend([[x(P[0],0)],[x(P[1],1)]])
    remaining=U
    queries=0
    with Solver(name='m22',bootstrap_with=C) as sol:
        while remaining:
            # Alternate sparse and dense unaccounted-for markings.
            m=((remaining & -remaining).bit_length()-1 if queries%2==0
               else remaining.bit_length()-1)
            assumptions=[mark(j) if m&(1<<j) else -mark(j) for j in range(f)]
            if not sol.solve(assumptions=assumptions):
                raise RuntimeError("ZERO",F,P,m,[t for j,t in enumerate(F) if m&(1<<j)])
            model=set(sol.get_model())
            A=[next(c for c in range(4) if x(v,c) in model) for v in range(n)]
            verify(F,P,A,m)
            # Same assignment works for every mask that marks only rainbow
            # triangles and covers each deficient off-path vertex at least once.
            good=U
            for j,(a,b,c) in enumerate(F):
                if len({A[a],A[b],A[c]})!=3:
                    good &= ~B[j]
            for v in off:
                if len({A[u] for u in N[v]})<min(3,len(N[v])):
                    hit=0
                    for j in inc[v]:
                        hit |= B[j]
                    good &= hit
            assert (good>>m)&1
            remaining &= ~good
            queries+=1
    return queries

def census(b,i,lengths):
    counts=Counter()
    for F,autos in cores(b,i):
        counts['cores']+=1
        for P in paths(b,autos,lengths):
            k=cover(F,P)
            counts['paths']+=1
            counts['masks']+=1<<len(F)
            counts['witnesses']+=k
            counts['maxcover']=max(counts['maxcover'],k)
    return [len(disks(b,i))]+[counts[k] for k in ('cores','paths','masks','witnesses','maxcover')]
'''
folder = Path(tempfile.mkdtemp(prefix="disk_fan_census_"))
module = folder / "census.py"
module.write_text(src)
print("Reusable module:", module, flush=True)
exec(compile(src, str(module), 'exec'))
print("b i | rooted cores path_orbits marking_cases verified_witnesses max_witnesses_for_one_path | seconds", flush=True)
start=monotonic()
for n in range(6,10):
    for b in range(n,5,-1):
        t=monotonic()
        result=census(b,n-b,range(4,b-1))
        print(b,n-b,*result,round(monotonic()-t,2),flush=True)
        if monotonic()-start>195:
            print("Stopping after a completed census row.",flush=True)
            raise SystemExit
```
