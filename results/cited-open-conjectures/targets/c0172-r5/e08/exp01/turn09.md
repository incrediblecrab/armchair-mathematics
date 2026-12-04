```python
from collections import Counter, defaultdict, deque
from functools import lru_cache
from itertools import combinations, permutations
from time import monotonic
from pysat.solvers import Solver

# Extend the SAME disk/fan test: replace marked faces of the tested cores
# by recursively composed triangular patches, not just by single tips.
# A sufficient interface is: accept any prescribed rainbow boundary, with
# all three corners seeing three colors inside the patch. Test this even
# after an arbitrary subset of its bounded faces is selected for recursion.
# Failure of this stronger interface is NOT a fan-test zero.

priority = [
    (7,112),(44,1408),(43,2752),(203,12992),(338,43264),(255,65280),
    (868,111104),(1951,499456),(2336,1196032),(1605,1643520),
    (3603,922368),(10056,5148672),(15521,15893504),
    (16252,33284096),(10654,43638784)]
other = [
    (2,4),(4,16),(2,16),(12,96),(10,160),(4,128),
    (32,512),(48,1536),(35,2240),(16,2048),
    (88,2816),(180,11520),(224,28672),(162,41472),(76,38912),
    (274,17536),(676,86528),(1044,267264),(1228,628736),(890,911360),(422,864256),
    (868,111104),(2610,668160),(4672,2392064),(6488,6643712),
    (7464,15286272),(5417,22188032),(2598,21282816),
    (2888,739328),(10056,5148672),(20728,21225472),(32504,66568192),
    (42836,175456256),(48652,398557184),(35421,580337664),(17180,562954240)]
core_counts = [
    [1],[1,1],[1,2,1],[3,4,5,4],[4,11,14,18,16],[12,28,53,69,88,78],
    [27,91,178,295,396,489,457],[82,291,685,1196,1867,2503,3071,2938]]
print("Previous census totals: cores, all path orbits, all marking cases, priority path orbits, priority marking cases",
      sum(map(sum,core_counts)),*map(sum,zip(*(priority+other))),*map(sum,zip(*priority)),flush=True)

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

def forms(F):
    E=defaultdict(list)
    for a,b,c in F:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            E[min(u,v),max(u,v)].append(w)
    def rooted(O):
        lab={v:i for i,v in enumerate(O)}
        found=set(); Q=deque([(O[0],O[-1],-1)])
        while Q:
            a,b,old=Q.popleft()
            for c in E[min(a,b),max(a,b)]:
                if c==old: continue
                if c not in lab: lab[c]=len(lab)
                tri=tuple(sorted((lab[a],lab[b],lab[c])))
                if tri not in found:
                    found.add(tri)
                    Q.extend(((a,c,b),(c,b,a)))
        return tuple(sorted(found))
    return (rooted(O) for O in permutations(range(3)))

@lru_cache(None)
def bits(f):
    U=(1<<(1<<f))-1
    return U,[U//((1<<(1<<j))+1)<<(1<<j) for j in range(f)]

def cover(F):
    f=len(F); n=1+max(max(t) for t in F)
    N=[set() for _ in range(n)]
    inc=[[] for _ in N]
    C=[]
    x=lambda v,c:1+4*v+c
    M=[1+4*n+j for j in range(f)]
    strict=M[-1]+1
    for v in range(n):
        X=[x(v,c) for c in range(4)]
        C.append(X)
        C.extend([-a,-b] for a,b in combinations(X,2))
    C.extend([[x(v,v)] for v in range(3)])
    for j,t in enumerate(F):
        for v in t: inc[v].append(j)
        for a,b in combinations(t,2):
            N[a].add(b); N[b].add(a)
            C.extend([-M[j],-x(a,c),-x(b,c)] for c in range(4))
    assert min(map(len,N))>=3
    for v,ns in enumerate(N):
        for a,b in combinations(range(4),2):
            z=[x(u,c) for u in ns for c in (a,b)]
            C.extend([z+[M[j] for j in inc[v]],z+[-strict]])
    U,B=bits(f)
    rem=U; w=0
    with Solver(name='m22',bootstrap_with=C) as S:
        universal=S.solve(assumptions=[strict]+M)
        while rem:
            if universal: m=(1<<f)-1
            else:
                m=(rem&-rem).bit_length()-1 if w%2==0 else rem.bit_length()-1
                if not S.solve(assumptions=[-strict]+[y if m>>j&1 else -y for j,y in enumerate(M)]):
                    return universal,w,m
            model=set(S.get_model())
            A=[next(c for c in range(4) if x(v,c) in model) for v in range(n)]
            assert A[:3]==[0,1,2]
            # Independent check on actual open neighborhoods in this expansion.
            NN=[set(z) for z in N]; AA=A[:]; good=U
            for j,t in enumerate(F):
                corn={A[v] for v in t}
                if len(corn)<3: good &= ~B[j]
                if m>>j&1:
                    assert len(corn)==3
                    for v in t: NN[v].add(len(AA))
                    NN.append(set(t)); AA.append(6-sum(corn))
            assert all(len({AA[u] for u in ns})>=3 for ns in NN)
            for v,ns in enumerate(N):
                if len({A[u] for u in ns})<3:
                    hit=0
                    for j in inc[v]: hit|=B[j]
                    good &=hit
            assert good>>m&1 and (not universal or good==U)
            rem &= ~good; w+=1
    return universal,w,None

print("triangular module order | rooted unrooted recursive-marking cases universal witnesses maxcover interface failures",flush=True)
start=monotonic()
for n in range(4,11):
    seen=set(); stats=Counter(); first=None
    for F in disks(3,n-3):
        ks=forms(F); key=next(ks)
        if key in seen: continue
        seen.add(key); seen.update(ks)
        allmarks,w,m=cover(F)
        stats['cores']+=1
        stats['univ']+=int(allmarks)
        stats['wit']+=w
        stats['max']=max(stats['max'],w)
        if m is not None:
            stats['fail']+=1
            if first is None: first=(F,m)
    assert len(seen)==len(disks(3,n-3))
    print(n,len(seen),stats['cores'],stats['cores']*(1<<(2*n-5)),stats['univ'],
          stats['wit'],stats['max'],stats['fail'],round(monotonic()-start,2),flush=True)
    if first is not None:
        print("First failure of the sufficient substitution interface (NOT a counterexample):",first,flush=True)
```
