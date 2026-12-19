```python
from itertools import combinations, product
from collections import Counter
from functools import lru_cache
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

# In the 89-edge, no-T branch EACH low vertex has an 18-vertex red
# neighbourhood A with 58 blue edges and minimum internal blue degree 6.
# Test A itself, independently of the number of global low cliques.
# First cover ALL A containing a red triangle of internal degree-six vertices.
start = monotonic()
n = 18
V = tuple(range(n))
P = tuple(combinations(V,2))
idx = {p:i for i,p in enumerate(P)}
def bit(i,j):
    return 1 << idx[min(i,j),max(i,j)]
groups = [tuple(range(5*i,5*i+5)) for i in range(3)]
roots = (0,5,10)
pairs = ((0,1),(0,2),(1,2))
incident = [[e for e,p in enumerate(pairs) if i in p] for i in range(3)]

# The three roots need exactly 18 blue incidences on the other 15 vertices.
# Every vertex sees at least one root, since A has no red K4. The private
# vertices at each root form a blue clique with that root (size at most 5).
# This forces exactly three double vertices, one on each root pair, and
# three private blue K5s. No vertex sees all three roots.
def allowed_shapes():
    ans = []
    for cnt in product(range(5),repeat=7):
        if sum(cnt)!=15:continue
        if any(sum(k for m,k in enumerate(cnt,1) if m>>i&1)!=6 for i in range(3)):continue
        if any(cnt[(1<<i)-1]>4 for i in range(3)):continue
        ans.append(cnt)
    return ans
assert allowed_shapes()==[(4,4,1,4,1,1,0)]

# For a double vertex y_ij let a,b be the numbers of its red neighbours
# in private cliques i,j. Both >=1 by the blue K6 prohibition. Because
# y_ij is red to root k, those two sets must be blue-complete across:
# a red cross edge gives a red K4 with y_ij and root k. In particular
# a+b<=5. The charged edges at this pair number 9+(a-1)(b-1).
# The three charges are disjoint, so there is at most ONE uncharged edge.
ab = [(a,b) for a in range(1,5) for b in range(1,5)
      if a+b<=5 and (a-1)*(b-1)<=1]
@lru_cache(None)
def representatives(a,b):
    # Two subsets of four non-root private vertices, modulo their common S4.
    A = frozenset(range(1,a+1))
    out=[]
    for h in range(max(0,a+b-4),min(a,b)+1):
        D=frozenset(range(1,h+1)) | frozenset(range(a+1,a+1+b-h))
        assert len(D)==b and len(A&D)==h
        out.append((A,D))
    return out

@lru_cache(None)
def contains(adj,candidates,k):
    if k==0:return True
    while candidates.bit_count()>=k:
        v=candidates & -candidates
        candidates ^= v
        if contains(adj,candidates & adj[v.bit_length()-1],k-1):return True
    return False

ALL=(1<<n)-1
def neighbours(mask):
    a=[0]*n
    for p,k in idx.items():
        if mask>>k&1:
            i,j=p
            a[i]|=1<<j;a[j]|=1<<i
    return tuple(a)

# Exact test for a 12-set with no red triangle: its complement is a
# hitting set of <=6 vertices for the red triples.
def has_T(red):
    tris=[]
    for i,j in P:
        if not red[i]>>j&1:continue
        w=red[i]&red[j]&~((1<<(j+1))-1)
        while w:
            v=w&-w;w^=v
            tris.append((1<<i)|(1<<j)|v)
    @lru_cache(None)
    def hit(ts,b):
        if not ts:return True
        if b==0:return False
        freq=Counter(i for t in ts for i in range(n) if t>>i&1)
        t=max(ts,key=lambda t:sum(freq[i] for i in range(n) if t>>i&1))
        while t:
            v=t&-t;t^=v
            if hit(tuple(u for u in ts if not u&v),b-1):return True
        return False
    return hit(tuple(tris),6)

def rup(cs,proof):
    with Solver(name='m22',bootstrap_with=cs) as ck:
        if not ck.propagate()[0]:return 0
        count=0
        for line in proof:
            if line.startswith('d'):continue
            c=list(map(int,line.split()))
            assert c.pop()==0
            assert not ck.propagate(assumptions=[-u for u in c])[0],('not RUP',count)
            count+=1
            if not c:return count
            ck.add_clause(c)
        assert not ck.propagate()[0]
        return count

def order_test(mask):
    adj=neighbours(mask)
    def lt(i,j):
        return idx[i,j]+1 if i<j else -idx[j,i]-1
    cs=[]
    for i,j,k in combinations(V,3):
        cs.extend([[-lt(i,j),-lt(j,k),lt(i,k)],[lt(i,j),lt(j,k),-lt(i,k)]])
    for i,j in P:
        if (adj[i]&~(1<<j))==(adj[j]&~(1<<i)):
            cs.append([lt(i,j)])
    # Exact shared-order test: a directed blue path a,f,b,e,c,d
    # forbids the chain a<b<c<d<e<f (no inducedness requirement).
    nb=[set(j for j in V if adj[i]>>j&1) for i in V]
    for a in V:
        for f in nb[a]:
            for b in nb[f]-{a}:
                for e in nb[b]-{a,f}:
                    for c in nb[e]-{a,b,f}:
                        for d in nb[c]-{a,b,e,f}:
                            cs.append([-lt(a,b),-lt(b,c),-lt(c,d),-lt(d,e),-lt(e,f)])
    with Solver(name='g4',bootstrap_with=cs,with_proof=True) as sol:
        timer=Timer(4,sol.interrupt);timer.start()
        try:ans=sol.solve_limited(expect_interrupt=True)
        finally:timer.cancel();timer.join()
        if ans is None:return "UNKNOWN",0
        if not ans:return "RUP",rup(cs,sol.get_proof())
        m=set(sol.get_model())
        order=tuple(sorted(V,key=lambda v:sum(lt(i,v) in m for i in V if i!=v)))
        assert all(not all(bit(i,j)&mask for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
                   for a,b,c,d,e,f in combinations(order,6))
        return "ordered A only",order

base=sum(bit(i,j) for G in groups for i,j in combinations(G,2))
allowed_extra=[(i,j,bit(i,j)) for i,j in P if i not in roots and j not in roots]
counts=Counter(); survivors=set()
for ds in product(ab,repeat=3):
    spare=1-sum((a-1)*(b-1) for a,b in ds)
    if spare<0:continue
    domain=[]
    for i in range(3):
        e,f=incident[i]
        domain.append(representatives(ds[e][pairs[e].index(i)],ds[f][pairs[f].index(i)]))
    for rep in product(*domain):
        skel=base
        for e,(i,j) in enumerate(pairs):
            di={5*i+v for v in rep[i][incident[i].index(e)]}
            dj={5*j+v for v in rep[j][incident[j].index(e)]}
            skel |= sum(bit(v,15+e) for v in set(groups[i]+groups[j])-di-dj)
            skel |= sum(bit(u,v) for u in di for v in dj)
        assert skel.bit_count()==58-spare
        counts["rooted skeletons"]+=1
        adj=neighbours(skel)
        deficient={v for v in V if adj[v].bit_count()<6}
        if sum(max(0,6-adj[v].bit_count()) for v in deficient)>2*spare:continue
        extras=[0] if not spare else [b for i,j,b in allowed_extra if not skel&b and deficient<={i,j}]
        for extra in extras:
            mask=skel|extra
            adj=neighbours(mask)
            if min(a.bit_count() for a in adj)<6:continue
            counts["minimum degree 6"]+=1
            red=tuple(ALL^(1<<i)^adj[i] for i in V)
            if contains(red,ALL,4):continue
            counts["no red K4"]+=1
            if contains(adj,ALL,6):continue
            counts["also no blue K6"]+=1
            if has_T(red):continue
            survivors.add(mask)
    contains.cache_clear()
print("root triangle of three internal degree-six vertices:",dict(counts),
      "distinct labelled no-T survivors",len(survivors),flush=True)

out=Counter();steps=0
for mask in sorted(survivors):
    if monotonic()-start>215:
        out["not attempted"]+=1
        continue
    ans,val=order_test(mask)
    out[ans]+=1
    if ans=="RUP":steps+=val
    elif out[ans]==1:print(ans,hex(mask),val,flush=True)
print("A order outcomes",dict(out),"checked RUP additions",steps,flush=True)

# Complementary case: all m internal degree-six vertices form a
# red-triangle-free set L, so m<=11; the eight degree-surplus units
# also give m>=10. For m=11, red maximum degree on L is <=5 (red
# neighbours form a blue clique); the resulting complement edge count
# already exceeds its induced peeling cap.
for m in (10,11):
    possibilities=[]
    for eL in range(m*(m-1)//2+1):
        r=m*(m-1)//2-eL
        if r>min(m*m//4,5*m//2) or eL>4*m-10:continue
        cut=6*m-2*eL
        eH=58-eL-cut
        if cut<0 or not 0<=eH<=4*(18-m)-10:continue
        possibilities.append((eL,cut,eH))
    print("no red low triangle; m =",m,"possible (e(L), cut, e(A\\L)):",possibilities,flush=True)
print("elapsed",round(monotonic()-start,1),flush=True)
```
