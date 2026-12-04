```python
from collections import Counter
from functools import cache
from itertools import combinations, product

# Close a gap in the component test: a rank-two component with a
# parallel arrow need not contain an induced rank-one cycle. Two such
# components must be tested against one another, not just against the
# 436 rank-one cycles. Also check the weighted single-component slice
# computation on every distinct low-rank topology.
catalog = """
00000.10000.10000 10000.00000.10000 00000.11000.11000 10000.10000.11000
11000.00000.11000 00000.11100.11100 10000.11000.11100 11000.10000.11100
11100.00000.11100 00000.11110.11110 10000.11100.11110 11000.11000.11110
11000.11000.21100 11100.10000.11110 11110.00000.11110 00000.11111.11111
10000.11110.11111 11000.11100.11111 11000.11100.21110 11100.11000.11111
11100.11000.21110 11110.10000.11111 11111.00000.11111 11000.11110.21111
11000.21100.22110 11100.11100.21111 11100.11100.22110 11110.11000.21111
21100.11000.22110 11000.21110.22111 11100.11110.22111 11100.21100.22111
11110.11100.22111 21100.11100.22111 21110.11000.22111 11000.22110.22211
11100.21110.22211 11110.11110.22211 21100.21100.22211 21110.11100.22211
22110.11000.22211 11100.22110.32211 22110.11100.32211 22110.22110.33222
"""
atoms = [tuple(map(int,s.replace(".",""))) for s in catalog.split()]
def flag(p):
    return p[10], (p[:5],p[5:10],tuple(p[10]-x for x in reversed(p[10:])))
def euler(f,g):
    v,X = f
    w,Y = g
    return v*w+sum(x*(y-z) for a,b in zip(X,Y)
                   for x,y,z in zip(a,b,(w,)+b[:-1]))
F = list(map(flag,atoms))
E = [[int(i==j)-euler(f,g) for j,g in enumerate(F)] for i,f in enumerate(F)]
out = [sum(1<<j for j,x in enumerate(row) if x) for row in E]
inc = [sum(1<<j for j in range(len(E)) if E[j][i]) for i in range(len(E))]
def ids(S):
    while S:
        b = S & -S
        yield b.bit_length()-1
        S -= b
@cache
def reach(S):
    z = 0
    for i in ids(S):
        z |= out[i]
    return z
def rank(S):
    V = list(ids(S))
    return 1-len(V)+sum(E[i][j] for i in V for j in V)
def ears(S):
    first = reach(S) & ~S
    last = 0
    for i in ids(S):
        last |= inc[i]
    todo = [(j,1<<j,S|first) for j in ids(first)]
    while todo:
        j,P,blocked = todo.pop()
        if (1<<j)&last:
            yield P
        else:
            todo.extend((k,P|(1<<k),blocked|out[j]) for k in ids(out[j]&~blocked))
cycles = set()
for i in range(len(E)):
    for P in ears(1<<i):
        S = P|(1<<i)
        if all((out[j]&S).bit_count()==1 for j in ids(S)):
            cycles.add(S)
one = {S for S in cycles if rank(S)==1}
two = {S for S in cycles if rank(S)==2}
for S in one:
    for P in ears(S):
        if rank(S|P)==2:
            two.add(S|P)
assert (len(one),len(two))==(436,4164)

# Exhaust all unordered pairs of cyclic SCC supports of scalar rank <=2.
pairhist = Counter()
missing = set()
low = [(S,reach(S),r) for r,group in ((1,one),(2,two)) for S in sorted(group)]
for (S,O,r),(H,Q,s) in combinations(low,2):
    if S&H or (O&H and Q&S):
        continue
    pairhist[r,s] += 1
    if r==s==2:
        missing.add(tuple(map(sum,zip(*(atoms[i] for i in ids(S|H))))))
print("Separate component pairs (including zero counts):",
      [(rs,pairhist[rs]) for rs in ((1,1),(1,2),(2,2))])
print("Extra rank-two + rank-two boundary tests:",len(missing),flush=True)

def lr(p):
    a,m,v = p[:5],p[5:10],p[10:]
    if sum(a)<sum(m):
        a,m=m,a
    cells = [(r,j) for r in range(5) for j in range(v[r]-1,a[r]-1,-1)]
    idx = {c:i for i,c in enumerate(cells)}
    spec = [(r,idx.get((r,j+1),-1),idx.get((r-1,j),-1)) for r,j in cells]
    val,cnt = [0]*len(cells),[0]*5
    def visit(i):
        if i==len(cells):
            return int(tuple(cnt)==m)
        r,right,up = spec[i]
        total = 0
        for x in range(val[up]+1 if up>=0 else 0,
                       1+(min(r,val[right]) if right>=0 else r)):
            if cnt[x]>=m[x] or (x and cnt[x]==cnt[x-1]):
                continue
            cnt[x]+=1
            val[i]=x
            total+=visit(i+1)
            cnt[x]-=1
        return total
    return visit(0)

extra = {p:lr(p) for p in missing}
print("Extra exact coefficient histogram:",sorted(Counter(extra.values()).items()))
print("Extra candidates:",[(p,c) for p,c in extra.items() if c<=3][:12])

# Compress the 4,164 rank-two supports by directed graph isomorphism:
# the path join -> fork and the two return branches uniquely specify it.
topologies = Counter()
reps = {}
for S in two:
    V = list(ids(S))
    fork, = [i for i in V if sum(E[i][j] for j in V)==2]
    join, = [j for j in V if sum(E[i][j] for i in V)==2]
    shared = [join]
    while shared[-1]!=fork:
        j, = ids(out[shared[-1]]&S)
        assert j not in shared
        shared.append(j)
    branches = []
    mapped = set(shared)
    for j in V:
        for _ in range(E[fork][j]):
            L = 1
            while j!=join:
                assert j not in mapped
                mapped.add(j)
                j, = ids(out[j]&S)
                L += 1
            branches.append(L)
    assert mapped==set(V) and len(branches)==2
    typ = (len(shared)-1,*sorted(branches))
    topologies[typ] += 1
    reps[typ] = (tuple(tuple(E[i][j] for j in V) for i in V),
                 tuple(V.index(i) for i in shared))
print("Rank-two topology = (shared length,branch lengths), support counts:",
      sorted(topologies.items()))

@cache
def dim(A,m):
    # All inputs and contractions here are strongly connected. Eliminate
    # a loopless vertex if the composite-matrix rank bound is vacuous.
    n = len(m)
    if n==1:
        l = A[0][0]
        return 0 if not l else m[0] if l==1 else 1+(l-1)*m[0]**2
    for i,d in enumerate(m):
        incoming = sum(A[j][i]*m[j] for j in range(n))
        outgoing = sum(A[i][j]*m[j] for j in range(n))
        if not A[i][i] and min(incoming,outgoing)<=d:
            V = [j for j in range(n) if j!=i]
            H = tuple(tuple(A[j][k]+A[j][i]*A[i][k] for k in V) for j in V)
            return dim(H,tuple(m[j] for j in V))
    # Strong non-cycle satisfying both simple-dimension-vector inequalities.
    assert sum(map(sum,A))>n
    assert all(sum(A[i][j]*m[j] for j in range(n))>=m[i] and
               sum(A[j][i]*m[j] for j in range(n))>=m[i] for i in range(n))
    return 1-sum(d*d for d in m)+sum(x*m[i]*m[j] for i,row in enumerate(A)
                                       for j,x in enumerate(row))

hist = Counter()
critical = Counter()
for typ,(A,shared) in sorted(reps.items()):
    m0 = tuple(1+(i in shared) for i in range(len(A)))
    critical[dim(A,m0)] += topologies[typ]
    for m in product((1,2,3),repeat=len(A)):
        d = dim(A,m)
        bottleneck = min(m[i] for i in shared)
        assert (d==2 if bottleneck==1 else d>=3)
        hist[min(d,3)] += 1
print("Weighted quotient dimensions at first shared-path doubling, all supports:",
      sorted(critical.items()))
print("All multiplicities 1..3 on one representative per topology, dimensions capped at 3:",
      sorted(hist.items()))
```
