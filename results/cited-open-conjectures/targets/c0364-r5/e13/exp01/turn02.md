```python
from collections import Counter
from functools import cache
from itertools import combinations, permutations
from time import monotonic

reps = """
0/1/5 0/2/4 0/3/3 1/1/4 1/2/3 2/2/2
02/02/35 02/03/25 02/04/15 02/05/05 02/13/24 02/14/14 03/03/15 03/03/24 03/04/05 03/04/14 03/13/14 04/04/04 04/04/13 13/13/13
003/024/135 003/025/035 004/024/035 004/025/025 024/024/033 024/024/114
0024/0024/0255 0035/0035/0035
""".split()
atoms = {p for rep in reps for p in permutations(rep.split("/"))}
atoms.update([("6","0","0"), ("0","6","0")])
atoms = sorted(atoms, key=lambda a: (len(a[0]), a))
assert len(atoms) == 114

# Store the six row lengths of each arm in separate bytes; no carries
# occur under any addition in the multiplicity box.
def pack(s):
    return sum(sum(int(h) >= j+1 for h in s) << (8*j) for j in range(6))
@cache
def unpack(x):
    return tuple((x >> (8*j)) & 255 for j in range(6))
B = [(len(a[0]), *map(pack, a)) for a in atoms]
def plus(a,b):
    return tuple(x+y for x,y in zip(a,b))
def times(n,a):
    return tuple(n*x for x in a)
def canon(a):
    return (a[0], *sorted(a[1:]))

# Exact LR tableaux. State at a row boundary: used content and the
# preceding row's endpoints after 0,1,...,k letters. Filling a row's
# j's requires both enough prior (j-1)'s in the reading word and
# strictly smaller entries above their columns.
def lr(L,U,N):
    if sum(L)+sum(U) != sum(N) or any(x>y for x,y in zip(L,N)):
        return 0
    U = tuple(x for x in U if x)
    if not U:
        return int(L == N)
    n = sum(x>0 for x in N)
    k = len(U)
    L,N = L[:n],N[:n]
    if k>n:
        return 0
    future = [0]*n
    mask = 0
    for r in reversed(range(n)):
        future[r] = mask.bit_count()
        mask |= (1<<N[r])-(1<<L[r])

    @cache
    def row(r,u,p):
        if r==n:
            return int(u==U)
        f = n-r-1
        if not f:
            end = L[r]
            for j in range(k):
                x = U[j]-u[j]
                if x<0 or (j and x>u[j-1]-u[j]):
                    return 0
                end += x
                if end>p[j]:
                    return 0
            return int(end==N[r])
        top = min(k,r+1)
        low,high = [],[]
        for j in range(k):
            # In f more rows, final content U[j+f] cannot exceed the
            # cumulative number of j's immediately after this row.
            a = max(0, U[j]-u[j]-future[r],
                    U[j+f]-u[j] if j+f<k else 0)
            b = min(U[j]-u[j], u[j-1]-u[j] if j else N[r]-L[r])
            if j>=top:
                b = 0
            if a>b:
                return 0
            if j<top:
                low.append(a)
                high.append(b)
        slo,shi = [0]*(top+1),[0]*(top+1)
        for j in reversed(range(top)):
            slo[j] = slo[j+1]+low[j]
            shi[j] = shi[j+1]+high[j]
        if not slo[0]<=N[r]-L[r]<=shi[0]:
            return 0
        v = list(u)
        ends = [L[r]]+[N[r]]*k
        def letters(j,pos):
            if j==top:
                return row(r+1,tuple(v),tuple(ends))
            a = max(low[j],N[r]-pos-shi[j+1])
            b = min(high[j],N[r]-pos-slo[j+1],p[j]-pos)
            # A column with k-1-j cells below needs an entry <= j+1.
            h = r+k-1-j
            if h<n:
                a = max(a,N[h]-pos)
            ans = 0
            for x in range(a,b+1):
                ends[j+1] = pos+x
                v[j] = u[j]+x
                ans += letters(j+1,pos+x)
            return ans
        return letters(0,L[r])

    ans = row(0,(0,)*k,(N[0],)*(k+1))
    row.cache_clear()
    return ans

@cache
def coeff(key):
    t,*arms = key
    # The three arms enter symmetrically as factors of the GL(6)
    # determinant multiplicity. Use the smallest as tableau content.
    U,L,H = sorted(map(unpack,arms), key=lambda v: (sum(v),v))
    return lr(L,U,tuple(t-x for x in H[::-1]))

def arrows(a,b):
    # Negative flag Euler form: center term -t_a*t_b; along each
    # arm count ordered column pairs with source height > target height.
    return sum(x>y for s,t in zip(a,b) for x in s for y in t)-len(a[0])*len(b[0])
E = [[arrows(a,b)+(i==j) for j,b in enumerate(atoms)] for i,a in enumerate(atoms)]
assert all(min(row)>=0 and row[i]==0 for i,row in enumerate(E))
assert all(coeff(canon(b))==1 for b in B)
ia,ib = atoms.index(("1","1","4")),atoms.index(("0035",)*3)
assert sorted((E[ia][ib],E[ib][ia]))==[1,3]
assert coeff(canon(plus(B[ia],B[ib])))==4

@cache
def frontier(ab,ba,ac,ca,bc,cb):
    # Simple directed cycles, retaining parallel-arrow choices. There
    # cannot be two vertex-disjoint cyclic components on three vertices.
    cycles = [(3,ab*ba),(5,ac*ca),(6,bc*cb),(7,ab*bc*ca+ac*cb*ba)]
    union,shared = 0,7
    for s,c in cycles:
        if c:
            union |= s
            shared &= s
    if not union:
        return 0,()
    edges = sum(e for s,e in ((3,ab+ba),(5,ac+ca),(6,bc+cb)) if (s&union)==s)
    d = edges-union.bit_count()+1
    assert min(3,d)==min(3,sum(c for _,c in cycles))
    if d>=3:
        return 3,(1,1,1)
    if d==2:
        return 2,tuple(2 if shared&(1<<i) else 1 for i in range(3))
    return 1,tuple(3 if union&(1<<i) else 1 for i in range(3))

@cache
def pair(i,j,a=1,b=1):
    return coeff(canon(plus(times(a,B[i]),times(b,B[j]))))

def partitions(b):
    t,x,y,z = b
    return (unpack(x),unpack(y),tuple(t-v for v in unpack(z)[::-1]))
def transpose(v):
    return tuple(sum(h>=j for h in v) for j in range(1,max(v)+1))

stats, exact, frontier_types = Counter(), Counter(), Counter()
planes111 = set()
witness4 = {}
start = monotonic()
def experiment():
    for i in range(len(B)):
        for j,k in combinations(range(i+1,len(B)),2):
            if not any("0" in atoms[h][2] for h in (i,j,k)):
                stats["width<=5"] += 1
                continue
            d,q = frontier(E[i][j],E[j][i],E[i][k],E[k][i],E[j][k],E[k][j])
            if not d:
                stats["acyclic"] += 1
                continue
            frontier_types[d,tuple(sorted(q))] += 1
            if any(pair(a,b)>=4 for a,b in ((i,j),(i,k),(j,k))):
                stats[d,"pruned by exact pair at ones"] += 1
                continue
            base = plus(plus(B[i],B[j]),B[k])
            if d<3:
                c = coeff(canon(base))
                if c>=4:
                    stats[d,"pruned by exact triple at ones"] += 1
                    continue
                if d==2 and c==3:
                    planes111.add(canon(base))
                if any((u>1 or v>1) and E[a][b]*E[b][a] and pair(a,b,u,v)>=4
                       for a,b,u,v in ((i,j,q[0],q[1]),(i,k,q[0],q[2]),(j,k,q[1],q[2]))):
                    stats[d,"pruned by exact increased pair"] += 1
                    continue
            target = base if d==3 else plus(plus(times(q[0],B[i]),times(q[1],B[j])),times(q[2],B[k]))
            c = coeff(canon(target))
            exact[d,c] += 1
            if c==4 and d not in witness4:
                witness4[d] = (tuple(atoms[h] for h in (i,j,k)),q,tuple(map(transpose,partitions(target))))
            if c<=3:
                print("FRONTIER HIT: c, atoms, multiplicities, conjugated boundary",
                      c,tuple(atoms[h] for h in (i,j,k)),q,tuple(map(transpose,partitions(target))),flush=True)
                return
        if i%15==0:
            print("finished first index",i,"seconds",round(monotonic()-start,1),
                  "LR cache",coeff.cache_info().currsize,flush=True)
    assert sum(stats.values())+sum(exact.values())==240464
    print("ALL SUPPORTS COMPLETE")
experiment()
print("frontier types (dimension at ones capped at 3, sorted multiplicity):",sorted(frontier_types.items()))
print("pruning and non-target counts:",dict(stats))
print("exact unpruned threshold counts (dimension class, coefficient):",sorted(exact.items()))
print("sharp examples:",witness4)
print("distinct symmetric plane boundaries of unit count three encountered at ones:",len(planes111))
```
