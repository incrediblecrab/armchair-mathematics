```python
from itertools import combinations
from collections import Counter, deque
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Follow the increasingly expensive step-2 overlap from turn 12.
# Find an exact minimum-D certificate for every odd order, not an
# extrapolation from finitely many SAT counts. Column j is numbered
# (x_j,y_j,a_j,b_j,p_j,q_j), with diamond terminals a_j,b_j.
def host(n):
    assert n >= 3 and n % 2
    g = [set() for _ in range(6*n)]
    def edge(i,j):
        assert i != j and j not in g[i]
        g[i].add(j); g[j].add(i)
    for j in range(n):
        edge(6*j, 6*((j+1)%n))
        edge(6*j+1, 6*((j+2)%n)+1)
        for a,b in ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)):
            edge(6*j+a,6*j+b)
    assert all(len(s)==3 for s in g)
    return g

def nearby(g):
    pairs=[]
    for i in range(len(g)):
        ds={i:0}; q=deque([i])
        while q:
            u=q.popleft()
            if ds[u]==3: continue
            for v in g[u]:
                if v not in ds: ds[v]=ds[u]+1; q.append(v)
        pairs.extend((i,j,d) for j,d in ds.items() if i<j)
    return pairs

def check(w,pairs):
    return all(w[i]!=w[j] or d>(1,1,2,3)['ABCD'.index(w[i])] for i,j,d in pairs)

# If a column is D-free, its two triangles must use just one C at a
# common centre: two C's in its diamond would be at distance <=2.
# Enumerate the resulting transmission relation directly.
cg=[set() for _ in range(6)]
for i,j in ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)):
    cg[i].add(j); cg[j].add(i)
from itertools import product
loc=nearby(cg)
relation=Counter(w[:2] for w in product('ABC',repeat=6) if check(w,loc))
assert set(relation)=={('A','A'),('B','B')}
print("D-free column relation (anchor signs, multiplicity)",sorted(relation.items()),flush=True)

# For ANY union of whole columns, ABC is possible iff the subgraph of
# C_n^2 induced on their indices is bipartite. Necessity follows from
# the relation. Sufficiency: AABBAC and BBAABC for the two signs.
# Every independent set of C_n^2 occupies <=floor(n/3) positions
# (cyclic gaps >=3); hence at least n-2*floor(n/3) columns need D.
# Two sign classes attaining this bound are positions 3i and 3i+1
# for 0<=i<floor(n/3). A D at a centre in every other column forms
# a 3-packing hitting ALL ABC-unsat unions of columns.
def lower(n):
    m=n//3; A={3*i for i in range(m)}; B={3*i+1 for i in range(m)}
    for t in (A,B):
        assert all((i+h)%n not in t for i in t for h in (1,2))
    U=set(range(n))-A-B; D={6*i+4 for i in U}
    assert len(D)==n-2*m
    return len(D)

def solve(n,pinned):
    g=host(n); ds=nearby(g); N=len(g); k=lower(n)
    def x(i,c): return 4*i+c+1
    F=[[x(i,c) for c in range(4)] for i in range(N)]
    for i in range(N):
        F.extend([-x(i,c),-x(i,b)] for c,b in combinations(range(4),2))
    for i,j,d in ds:
        F.extend([-x(i,c),-x(j,c)] for c,h in enumerate((1,1,2,3)) if d<=h)
    F.extend([x(i,'ABCD'.index(a))] for i,a in enumerate(pinned))
    # Redundant column-sign encoding makes lower-bound-tight solves cheap.
    sign=lambda j,c:4*N+2*j+c+1
    for j in range(n):
        F.append([x(6*j+t,3) for t in range(6)]+[sign(j,0),sign(j,1)])
        for h in (1,2):
            F.extend([-sign(j,c),-sign((j+h)%n,c)] for c in range(2))
    F+=CardEnc.atmost([x(i,3) for i in range(N)],k,top_id=4*N+2*n,
                      encoding=EncType.seqcounter).clauses
    with Solver(name='g4',bootstrap_with=F) as H:
        if not H.solve(): return None
        M=set(H.get_model())
    w=''.join(next('ABCD'[c] for c in range(4) if x(i,c) in M) for i in range(N))
    assert w.startswith(pinned) and w.count('D')==k and check(w,ds)
    return tuple(w[i:i+6] for i in range(0,len(w),6))

# Each path of length <=3 moves at most six columns in total on the
# integer lift. Thus all conflicts are tested by contiguous seven-column
# windows. A word P^t Z, |P|=3, has exactly the same seven-column windows
# for EVERY t>=3: a window crosses the fixed defect Z or stays in the
# periodic bulk. Directly inspect the lifted induced graph of each window.
def windows(cols):
    n=len(cols)
    return {tuple(cols[(i+j)%n] for j in range(7)) for i in range(n)}
def window_graph():
    g=[set() for _ in range(42)]
    def e(i,j): g[i].add(j); g[j].add(i)
    for j in range(7):
        if j+1<7: e(6*j,6*(j+1))
        if j+2<7: e(6*j+1,6*(j+2)+1)
        for a,b in ((0,2),(1,3),(2,4),(2,5),(3,4),(3,5),(4,5)):
            e(6*j+a,6*j+b)
    return nearby(g)
wp=window_graph()
P=('AABBAC','BBAABC','CCAABD')
assert sum(w.count('D') for w in P)==1
for r in range(3):
    m=11 if r!=1 else 10
    n=3*m+r
    for b in range(m-2):
        t=m-b
        result=solve(n,''.join(P*t))
        if result is not None: break
    if result is None:
        print("No fixed-bulk optimum for residue",r,"through defect length",3*b+r,flush=True)
        continue
    Z=result[3*t:]
    ref=windows(P*3+Z)
    assert all(check(''.join(v),wp) for v in ref)
    assert ref==windows(P*4+Z)==windows(result)
    assert sum(w.count('D') for w in Z)==b+r
    small=[]
    for h in range(3,3*(b+3)+r,2):
        if h%3!=r: continue
        w=solve(h,'')
        assert w is not None
        small.append((h,w))
    print("residue",r,"bulk P",P,"defect columns Z",Z,
          "valid for n=3t+len(Z), t>=3, n odd",
          "distinct radius-three windows verified",len(ref),
          "short exceptions solved individually",small,flush=True)
    for t2 in range(3,47):
        word=P*t2+Z; h=len(word)
        if h%2==0: continue
        w=''.join(word); g=host(h); ds=nearby(g)
        assert windows(word)==ref and check(w,ds) and w.count('D')==lower(h)
    print("certified minimum D for residue",r,": n-2*floor(n/3);",
          "original seed-pair hitting minimum 1 (either centre of any diamond)",flush=True)
```
