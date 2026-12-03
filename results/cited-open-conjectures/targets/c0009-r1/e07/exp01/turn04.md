```python
from itertools import combinations, permutations
from functools import lru_cache
from threading import Timer
from time import monotonic
from hashlib import sha256
from pysat.solvers import Solver
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType

V = range(20)
P = list(combinations(V,2))
patterns = [(0,)+s for s in permutations(range(1,5)) if s[0]<s[-1]]
def key(s): return frozenset(tuple(sorted((s[i-1],s[i]))) for i in range(5))
number = {key(s):i for i,s in enumerate(patterns)}
pool = IDPool()
E = {p:pool.id() for p in P}
def e(i,j): return E[min(i,j),max(i,j)]
F = [[-e(i,j),-e(i,k),-e(j,k)] for i,j,k in combinations(V,3)]
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs): F.append([x for x in xs if x is not False])
for v in V:
    F.extend(CardEnc.atmost([e(v,j) for j in V if j!=v],8,vpool=pool,
                            encoding=EncType.seqcounter).clauses)

@lru_cache(None)
def inward(h,i,j,k):
    if j-i+1<k: return False
    if k==1: return True
    skip = inward(h,i+h,j-1+h,k)
    tail = inward(1-h,i+1-h,j-h,k-1)
    z = pool.id()
    add(neg(skip),z)
    add(e(i,j),neg(tail),z)
    add(-z,skip,-e(i,j))
    add(-z,skip,tail)
    add(-z,inward(h,i,j,k-1))
    return z

for h in (0,1):
    for i,j in P:
        add(neg(inward(h,i,j,9)))
for k,m in ((3,5),(4,7),(5,10),(6,12),(7,15),(8,17)):
    for i in range(21-m):
        j=i+m-1
        add(*(inward(0,v,j,k) for v in range(i,j-k+2)),
            *(inward(1,i,v,k) for v in range(i+k-1,j+1)))

# A k-subset of a single blue neighborhood is a red clique, in particular
# it realizes both path orientations. Communicate this to the path flags.
for w in V:
    for h in (0,1):
        for i in V:
            if i==w: continue
            prev=[True]+[False]*7
            for j in (range(i+1,20) if h==0 else range(i-1,-1,-1)):
                if j!=w:
                    cur=prev.copy()
                    for r in range(1,8):
                        if prev[r-1] is False: continue
                        if prev[r] is False and prev[r-1] is True:
                            cur[r]=e(w,j)
                        else:
                            z=pool.id()
                            add(neg(prev[r]),z)
                            add(-e(w,j),neg(prev[r-1]),z)
                            cur[r]=z
                    prev=cur
                for r in range(3,8):
                    if prev[r] is not False:
                        add(-e(w,i),neg(prev[r]),inward(h,min(i,j),max(i,j),r+1))

# Both ends of a maximal triangle-free nonbipartite graph have a rooted
# C5. Orient the host so the smaller of the two ends' least pattern
# indices is at the left. Therefore the tail q..11 of this partition
# excludes patterns <q at BOTH ends, not just the left.
Z={}
for end in (0,19):
    for x in V:
        if x==end: continue
        row=[]
        for a in V:
            if a in (end,x): continue
            z=Z[end,x,a]=pool.id()
            F.extend([[-z,e(end,a)],[-z,e(x,a)],[-e(end,a),-e(x,a),z]])
            row.append(z)
        F.append([e(end,x)]+row)

# Disjunctions for contiguous ranges of common-neighbor witnesses.
@lru_cache(None)
def block(end,y,i,j):
    if j==i: return Z.get((end,y,i),False)
    mid=(i+j)//2
    a,b=block(end,y,i,mid),block(end,y,mid+1,j)
    if a is False: return b
    if b is False: return a
    z=pool.id()
    add(-a,z); add(-b,z); add(a,b,-z)
    return z
def cover(end,y,l,r,i=0,j=19):
    if r<i or j<l: return []
    if l<=i and j<=r:
        z=block(end,y,i,j)
        return [] if z is False else [z]
    mid=(i+j)//2
    return cover(end,y,l,r,i,mid)+cover(end,y,l,r,mid+1,j)
for end in (0,19):
    for y in V:
        if y!=end: block(end,y,0,19)
base=len(F)
print("common variables/clauses",pool.top,base,flush=True)

@lru_cache(None)
def pat(end,x,y,a,b):
    s=(end,a,x,y,b)
    rank={v:i for i,v in enumerate(sorted(s,reverse=end==19))}
    return number[key(tuple(rank[v] for v in s))]
def formula(q):
    A=F.copy()
    for end in (0,19):
        for x,y in permutations([v for v in V if v!=end],2):
            for a in V:
                if a in (end,x,y): continue
                good=[]; bad=[]
                group=[]
                last=None
                for b in range(21):
                    val=(None if b in (20,end,x,y,a) else pat(end,x,y,a,b)>=q)
                    if val!=last and group:
                        (good if last else bad).extend(cover(end,y,group[0],group[-1]))
                        group=[]
                    if val is not None: group.append(b)
                    last=val
                prefix=[-e(x,y),-Z[end,x,a]]
                # If y is a nonneighbor of the end, saturation supplies
                # at least one allowed witness. Every witness is allowed.
                A.append(prefix+[e(end,y)]+good)
                if x<y:
                    for z in bad: A.append(prefix+[-z])
    assert len(F)==base
    return A

def check(A,proof):
    digest=sha256()
    n=0
    with Solver(name='m22') as Q:
        conflict=False
        for c in A:
            if not Q.add_clause(c,no_return=False):
                conflict=True
                break
        for line in proof:
            digest.update((line+'\n').encode())
            if line.startswith('d'): continue
            c=list(map(int,line.split()))
            assert c.pop()==0 and 0 not in c
            if not conflict:
                assert not Q.propagate(assumptions=[-x for x in c])[0],(n,c)
                conflict=not Q.add_clause(c,no_return=False)
            n+=1
            if not c: break
        assert conflict
    return n,digest.hexdigest()

def recount(model):
    B={p for p in P if E[p] in model}
    red=[0,0]; ns=nt=tri=0
    for s in combinations(V,9):
        ns+=1
        for h,t in enumerate((s,s[::-1])):
            p=[t[0],t[8],t[1],t[7],t[2],t[6],t[3],t[5],t[4]]
            red[h]+=all(tuple(sorted(uv)) not in B for uv in zip(p,p[1:]))
    for a,b,c in combinations(V,3):
        nt+=1
        tri+=((a,b) in B and (a,c) in B and (b,c) in B)
    print("BLUE",sorted(B),"nine-subsets/triples/direct/reflected/triangles",
          ns,nt,*red,tri,flush=True)
    assert (ns,nt,*red,tri)==(167960,1140,0,0,0)

start=monotonic()
for q,seconds in ((10,35),(9,40),(11,24),(8,44),(7,40),(6,40),(5,35)):
    if monotonic()-start>235: break
    if 'cert' in globals() and q>=cert: continue
    A=formula(q)
    with Solver(name='g4',bootstrap_with=A,with_proof=True) as S:
        alarm=Timer(min(seconds,245-(monotonic()-start)),S.interrupt)
        alarm.daemon=True; alarm.start()
        try: ans=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("min over both ends >=",q,"clauses",len(A),"status",ans,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            recount(set(S.get_model()))
            break
        if ans is False:
            print("verified RUP additions / SHA-256",check(A,S.get_proof()),flush=True)
            cert=q
```
