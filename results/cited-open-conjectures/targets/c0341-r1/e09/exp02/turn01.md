```python
import itertools as it
from collections import Counter
import numpy as np
import networkx as nx
from pysat.solvers import Solver

# Label each private path pair by its shorter length: 1=(1,6), 2=(2,5), 3=(3,4).
colors = [sum(1 << i for i in p) for p in it.combinations(range(5), 2)]
K = np.array([[not (a & b) for b in colors] for a in colors], dtype=np.int64)
reach = {d: np.linalg.matrix_power(K, d) > 0 for d in range(1, 7)}
ok = {d: reach[d] & reach[7-d] for d in (1, 2, 3)}
for d, overlaps in [(1, {0}), (2, {1, 2}), (3, {0, 1})]:
    assert all(ok[d][i,j] == ((a & b).bit_count() in overlaps)
               for i,a in enumerate(colors) for j,b in enumerate(colors))

def edge(a, b):
    return tuple(sorted((a, b)))

def cores():
    O = nx.Graph()
    O.add_edges_from((i,j) for i in range(6) for j in range(i+1,6) if i//2 != j//2)
    I = nx.Graph()
    rings = set()
    for i in range(5):
        a,b = 1+i,6+i
        for e in [(0,a),(11,b),(a,b),(a,6+(i-1)%5)]:
            I.add_edge(*e)
        for e in [edge(a,1+(i+1)%5),edge(b,6+(i+1)%5)]:
            I.add_edge(*e)
            rings.add(e)
    return [('O',O,(0,2),set()), ('I-ring',I,(1,2),rings),
            ('I-spoke',I,(0,1),rings), ('I-cross',I,(1,6),rings)]

def short_cycles(G):
    # A non-paired simple cycle projects to a simple core cycle.
    out = []
    def walk(path):
        a,u = path[0],path[-1]
        if len(path) >= 3 and a in G[u] and path[1] < u:
            out.append([edge(x,y) for x,y in zip(path,path[1:]+[a])])
        if len(path) < 5:
            for v in G[u]:
                if v > a and v not in path:
                    walk(path+[v])
    for a in G:
        walk([a])
    return sorted(out,key=len)

def make_rows(base, octa):
    m = len(base)
    if octa:
        A = np.array(list(it.product((1,2,3),repeat=m)), dtype=np.uint8)
        return A, (A != base).sum(axis=1).astype(np.uint8)
    parts, radii = [base.reshape(1,-1)], [np.zeros(1,dtype=np.uint8)]
    for h in range(1,5):
        C = np.array(list(it.combinations(range(m),h)))
        D = np.array(list(it.product((1,2),repeat=h)))
        A = np.tile(base,(len(C),len(D),1))
        for t in range(h):
            j = C[:,t,None]
            A[np.arange(len(C))[:,None],np.arange(len(D))[None,:],j] = (
                (base[j].astype(int)-1+D[None,:,t])%3+1)
        parts.append(A.reshape(-1,m))
        radii.append(np.full(len(C)*len(D),h,dtype=np.uint8))
    return np.concatenate(parts), np.concatenate(radii)

# Ordered rim states (opposite overlaps): (2,2), (1,2), (2,1).
rim_states = [(3,12,3,12), (3,12,17,12), (3,12,3,20)]

def classify(n,E,R,A):
    N,m = A.shape
    if not N:
        return np.zeros(0,dtype=np.uint8), []
    full = (1 << N)-1
    def bits(a):
        return int.from_bytes(np.packbits(a,bitorder='little').tobytes(),'little')
    by = [[0]+[bits(A[:,j]==d) for d in (1,2,3)] for j in range(m)]
    covers = [[by[j][1]|by[j][3], by[j][2]|by[j][3], by[j][2]] for j in range(m)]
    def X(v,i): return 1+10*v+i
    def T(j,d): return 10*n+3*j+d
    clauses = []
    for v in range(n):
        clauses.append([X(v,i) for i in range(10)])
        clauses.extend([-X(v,i),-X(v,j)] for i,j in it.combinations(range(10),2))
    for j,(u,v) in enumerate(E):
        for d in (1,2,3):
            clauses.extend([-T(j,d),-X(u,i),-X(v,h)]
                           for i in range(10) for h in range(10) if not ok[d][i,h])
    signature = np.zeros(N,dtype=np.uint8)
    calls = []
    for s,rs in enumerate(rim_states):
        fixed = [[X(v,colors.index(c))] for v,c in zip(R,rs)]
        pending, yes, sat, unsat = full, 0, 0, 0
        with Solver(name='g3',bootstrap_with=clauses+fixed) as S:
            while pending:
                i = (pending & -pending).bit_length()-1
                ass = [T(j,int(d)) for j,d in enumerate(A[i])]
                covered = full
                if S.solve(assumptions=ass):
                    sat += 1
                    model = set(S.get_model())
                    f = [next(c for h,c in enumerate(colors) if X(v,h) in model)
                         for v in range(n)]
                    assert tuple(f[v] for v in R)==rs
                    for j,(u,v) in enumerate(E):
                        covered &= covers[j][(f[u]&f[v]).bit_count()]
                    yes |= covered
                else:
                    unsat += 1
                    for lit in S.get_core() or []:
                        j,d = divmod(lit-10*n-1,3)
                        covered &= by[j][d+1]
                assert (covered >> i)&1
                pending &= ~covered
        flags = np.unpackbits(np.frombuffer(yes.to_bytes((N+7)//8,'little'),
                                             dtype=np.uint8),bitorder='little')[:N]
        signature |= flags.astype(np.uint8) << s
        calls.append((sat,unsat))
    return signature,calls

hist = {'O':Counter(),'I':Counter()}
examples = {}
for name,G,marked,rings in cores():
    assert nx.check_planarity(G)[0]
    u,v = marked
    c,d = sorted(set(G[u]) & set(G[v]))
    R = (u,c,v,d)
    rim = {edge(R[i],R[(i+1)%4]) for i in range(4)}
    H = G.copy()
    H.remove_edge(u,v)
    E = sorted({edge(a,b) for a,b in H.edges}-rim)
    J = {e:i for i,e in enumerate(E)}
    base = np.array([2 if e in rings else 1 for e in E],dtype=np.uint8)
    A,radius = make_rows(base,name=='O')
    before = len(A)
    for h,group in it.groupby(short_cycles(H),len):
        good = np.ones(len(A),dtype=bool)
        for C in group:
            # Every alternative length is >=4, hence cannot occur on a
            # 3- or 5-cycle with at least two other core edges.
            total = sum((A[:,J[e]] for e in C if e in J),sum(e in rim for e in C))
            good &= (total!=3) & (total!=5)
        A,radius = A[good],radius[good]
    sig,calls = classify(len(G),E,R,A)
    counts = Counter(map(int,sig))
    hist[name[0]].update(counts)
    print(name,'rim',R,'eligible',len(A),'of',before,'state_masks',dict(sorted(counts.items())),
          'SAT/UNSAT batches',calls,flush=True)
    if name!='O':
        print('  eligible by radius',np.bincount(radius,minlength=5).tolist(),flush=True)
    for s in counts:
        i = int(np.flatnonzero(sig==s)[0])
        examples.setdefault((name[0],s),(name,R,E,''.join(map(str,A[i]))))

def swap(s):
    return (s&1) | ((s&2)<<1) | ((s&4)>>1)

# Each of the two actions on overlap coordinates has four dihedral lifts.
# In a crossing odd cycle some excursion has parity opposite to that of
# the unit rim route. Its length is >=7-dist_rim by disk eligibility;
# its complementary route has length >=dist_rim (neither disk has a chord).
for a,b in [('O','I'),('I','I')]:
    good = bad = 0
    unresolved = []
    for x,n in sorted(hist[a].items()):
        for y,m in sorted(hist[b].items()):
            for flip,z in enumerate((y,swap(y))):
                if x & z:
                    good += 4*n*m
                else:
                    bad += 4*n*m
                    unresolved.append((x,y,flip))
    print(a,b,'ordered aligned pairs: integral coloring',good,'need fractional test',bad,
          'unresolved signatures',unresolved,flush=True)
    for x,y,flip in unresolved[:6]:
        print(' representers',examples[a,x],examples[b,y],'swap',flip,flush=True)
```
