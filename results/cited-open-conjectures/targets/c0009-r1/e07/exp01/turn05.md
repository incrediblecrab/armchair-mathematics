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
pairs = list(combinations(V,2))
patterns = [(0,)+p for p in permutations(range(1,5)) if p[0]<p[-1]]
def key(p):
    return frozenset(tuple(sorted((p[i-1],p[i]))) for i in range(5))
idx = {key(p):q for q,p in enumerate(patterns)}
pool = IDPool()
E = {p:pool.id() for p in pairs}
def e(a,b): return E[min(a,b),max(a,b)]
F = [[-e(a,b),-e(b,c),-e(a,c)] for a,b,c in combinations(V,3)]
def neg(x): return not x if type(x) is bool else -x
def add(*xs):
    if not any(x is True for x in xs): F.append([x for x in xs if x is not False])
for a in V:
    F.extend(CardEnc.atmost([e(a,b) for b in V if a!=b],8,vpool=pool,
                            encoding=EncType.seqcounter).clauses)

@lru_cache(None)
def path(h,i,j,k):
    if j-i+1<k: return False
    if k==1: return True
    skip=path(h,i+h,j-1+h,k)
    tail=path(1-h,i+1-h,j-h,k-1)
    z=pool.id()
    add(neg(skip),z); add(e(i,j),neg(tail),z)
    add(-z,skip,-e(i,j)); add(-z,skip,tail)
    add(-z,path(h,i,j,k-1))
    return z

for i,j in pairs:
    for h in (0,1): add(neg(path(h,i,j,9)))

# A blue pair on the required outer side always supplies a red step.
# Even t needs equal numbers of pairs; odd t needs an extra pair
# on both sides unless both orientations of the seed are guaranteed.
small = [(1,1),(2,3),(3,5),(4,7),(5,10),(6,12),(7,15),(8,17)]
for k,m in small:
    t=9-k
    widths = {((t+1)//2,)*2} if k>2 else {
        (t//2,(t+1)//2),((t+1)//2,t//2)}
    for l,r in sorted(widths):
        if 2*(l+r)+m>20: continue
        for seq in combinations(V,2*(l+r)):
            if seq[2*l]-seq[2*l-1]-1>=m:
                F.append([-e(a,b) for a,b in zip(seq[::2],seq[1::2])])
    if k>=3:
        for i in range(21-m):
            j=i+m-1
            add(*(path(0,v,j,k) for v in range(i,j-k+2)),
                *(path(1,i,v,k) for v in range(i+k-1,j+1)))

# Saturate every pair, not just pairs touching the distinguished ends.
Z={}
for i,j in pairs:
    row=[]
    for a in V:
        if a in (i,j): continue
        z=Z[i,j,a]=pool.id()
        F.extend([[-z,e(i,a)],[-z,e(j,a)],[-e(i,a),-e(j,a),z]])
        row.append(z)
    F.append([e(i,j)]+row)
def w(i,j,a): return Z[min(i,j),max(i,j),a]

# Each induced P4 in a maximal triangle-free graph extends to a C5:
# its nonadjacent endpoints must have a common neighbor. This works
# also when the distinguished end is INTERNAL to the four-vertex path.
# Precompute compatibility by ranks, leaving all four positions free.
layouts=[]
for end in (0,19):
    rank=lambda a: a if end==0 else 19-a
    for triple in combinations([a for a in V if a!=end],3):
        four=(end,)+triple
        for u,v,x,y in permutations(four):
            if u>=y: continue
            slots=[]
            for b in V:
                if b in four: continue
                cyc=(u,v,x,y,b)
                ordered=sorted(cyc,key=rank)
                q=idx[key(tuple(ordered.index(i) for i in cyc))]
                slots.append((q,w(u,y,b)))
            layouts.append(((-e(u,v),-e(v,x),-e(x,y),e(u,y)),tuple(slots)))

# Every triple with just one blue edge also extends to a C5: its
# isolated vertex has a common neighbor with each endpoint of that edge.
# The two witnesses differ because the edge cannot lie in a triangle.
triples=[]
for end in (0,19):
    for a,b in combinations([v for v in V if v!=end],2):
        for z,x,y in ((end,a,b),(a,end,b),(b,end,a)):
            slots=[{},{}]
            for u,v in permutations([i for i in V if i not in (z,x,y)],2):
                cyc=(z,u,x,y,v)
                ordered=sorted(cyc,reverse=end==19)
                q=idx[key(tuple(ordered.index(i) for i in cyc))]
                for row,h,d in ((slots[0],x,u),(slots[1],y,v)):
                    lit=w(z,h,d)
                    row[lit]=max(row.get(lit,-1),q)
            triples.append(((-e(x,y),e(z,x),e(z,y)),slots))

# Every blue edge uv is in a C5 in this saturated nonbipartite graph.
# If not, every x in N(v) other than u has no blue neighbor outside
# N(u): such a neighbor y, and a common neighbor of u,y, close a C5.
# By saturation such x is then a twin of u. Since N(v) consists of
# twins of u, diameter <=2 implies every vertex is in N(u) or a twin
# of u; this would make the graph bipartite.
supports={}
for end in (0,19):
    for a in V:
        if a==end: continue
        rows=[{}, {}, {}]
        for x,y,b in permutations([i for i in V if i not in (end,a)],3):
            cyc=(end,a,x,y,b)
            ordered=sorted(cyc,reverse=end==19)
            q=idx[key(tuple(ordered.index(i) for i in cyc))]
            for row,lit in zip(rows,(e(a,x),e(x,y),e(b,end))):
                row[lit]=max(row.get(lit,-1),q)
        supports[end,a]=rows

def formula(q):
    A=F.copy()
    for prefix,slots in layouts:
        good=[lit for c,lit in slots if c>=q]
        if len(good)<len(slots): A.append([*prefix,*good])
    for prefix,slots in triples:
        for row in slots:
            good=[lit for lit,c in row.items() if c>=q]
            if len(good)<len(row): A.append([*prefix,*good])
    for (end,a),rows in supports.items():
        for row in rows:
            A.append([-e(end,a)]+[lit for lit,c in row.items() if c>=q])
    for end in (0,19):
        for s in combinations(range(1,20),4):
            t=(end,)+tuple(j if end==0 else 19-j for j in s)
            for p in patterns[:q]:
                A.append([-e(t[p[i-1]],t[p[i]]) for i in range(5)])
    return A

def check(A,pr):
    sha=sha256(); n=0; conflict=False
    with Solver(name='m22') as Q:
        for c in A:
            if not Q.add_clause(c,no_return=False):
                conflict=True; break
        for line in pr:
            sha.update((line+'\n').encode())
            if line.startswith('d'): continue
            c=list(map(int,line.split()))
            assert c.pop()==0 and 0 not in c
            if not conflict:
                assert not Q.propagate(assumptions=[-a for a in c])[0],(n,c)
                conflict=not Q.add_clause(c,no_return=False)
            n+=1
            if not c: break
        assert conflict
    return n,sha.hexdigest()

def recount(model):
    blue={p for p in pairs if E[p] in model}
    red=[0,0]; ns=nt=tri=0
    for s in combinations(V,9):
        ns+=1
        for h,t in enumerate((s,s[::-1])):
            p=(t[0],t[8],t[1],t[7],t[2],t[6],t[3],t[5],t[4])
            red[h]+=all(tuple(sorted(uv)) not in blue for uv in zip(p,p[1:]))
    for a,b,c in combinations(V,3):
        nt+=1; tri+=((a,b) in blue and (b,c) in blue and (a,c) in blue)
    print("BLUE",sorted(blue),"nine-subsets/triples/direct/reflected/triangles",
          ns,nt,*red,tri,flush=True)
    assert (ns,nt,*red,tri)==(167960,1140,0,0,0)

print("base vars/clauses; rooted P4 and single-edge-triple layouts:",
      pool.top,len(F),len(layouts),len(triples),flush=True)
start=monotonic()
cert=10
for q,sec in ((8,48),(9,60),(7,60),(6,55),(5,40)):
    if q>=cert: continue
    left=240-(monotonic()-start)
    if left<5: break
    A=formula(q)
    with Solver(name='g4',bootstrap_with=A,with_proof=True) as S:
        alarm=Timer(min(sec,left),S.interrupt)
        alarm.daemon=True; alarm.start()
        try: ans=S.solve_limited(expect_interrupt=True)
        finally: alarm.cancel(); alarm.join()
        print("min over both ends >=",q,"clauses",len(A),"result",ans,
              "conflicts",S.accum_stats()['conflicts'],flush=True)
        if ans is True:
            recount(set(S.get_model())); break
        if ans is False:
            print("verified RUP additions / SHA-256",check(A,S.get_proof()),flush=True)
            cert=q
```
