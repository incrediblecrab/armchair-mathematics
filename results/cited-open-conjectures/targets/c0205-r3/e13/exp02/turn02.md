```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# Measure exactly how close the four B->A arcs can get, over all 70^2
# placements. Use direct vertex-deletion clauses, without a portal matching
# assumption or any fragment-disjointness or forest pruning.
start = monotonic()
I = range(8)
V = range(19)
Z = (16, 17, 18)
ALL = (1 << 19) - 1
g = (16,16,17,17,17,18,18,18)
H = [(8,2),(9,5),(10,0),(13,1)] + [(8+i,g[i]) for i in I] + [(g[i],i) for i in I]
nv = 0
def var():
    global nv
    nv += 1
    return nv

C = []
def atmost(xs,k):
    C.extend([[-x for x in t] for t in combinations(xs,k+1)])
def exactly(xs,k):
    assert 0 <= k <= len(xs)
    atmost(xs,k)
    atmost([-x for x in xs],len(xs)-k)

P,Q = [var() for i in I],[var() for i in I]
for block in (P,Q):
    exactly(block,4)
    # 3,4 are indistinguishable leaves of G1; likewise 6,7 of G2.
    # Their labels may be permuted independently on each side.
    C.extend([[-block[4],block[3]],[-block[7],block[6]]])

E = {}
for i in I:
    for j in I:
        if i != j:
            E[i,j], E[8+i,8+j] = var(),var()
            C.extend([[-E[i,j],P[i],-P[j]],[-E[8+i,8+j],-Q[i],Q[j]]])
    for z in Z:
        E[i,z], E[z,8+i] = var(),var()
for u in V:
    exactly([x for (a,b),x in E.items() if a==u],
            (3 if u<8 else 4)-sum(a==u for a,b in H))
    exactly([x for (a,b),x in E.items() if b==u],
            (3 if 8<=u<16 else 4)-sum(b==u for a,b in H))

def mask(xs):
    return sum(1<<i for i in xs)
def bits(m):
    while m:
        t = m & -m
        yield t.bit_length()-1
        m ^= t

# For nonempty X in A there must be an exit after any two deletions
# outside X in A+Z. Dually impose entries for X in B. Other partitions
# are separated on demand by exact reachability below.
for m in range(1,256):
    if m.bit_count()==1:
        continue
    inside = list(bits(m))
    outside = list(bits(255^m))+list(Z)
    for s in combinations(outside,2):
        rem = [j for j in outside if j not in s]
        C.append([E[i,j] for i in inside for j in rem])
        C.append([E[8+j if j<8 else j,8+i] for i in inside for j in rem])

gates = []
for e in H[:4]:
    u,v = e
    U,S = [var() for i in V],[var() for i in V]
    gates.append(U[u])
    atmost(S,2)
    C.extend([[-U[v]],[-S[v]]])
    C.extend([[-U[i],-S[i]] for i in V])
    C.extend([[-U[a],U[b],S[b]] for a,b in H if (a,b)!=e])
    C.extend([[-U[a],U[b],S[b],-x] for (a,b),x in E.items()])

deleted = [mask(s) for k in range(3) for s in combinations(V,k)]
assert len(deleted)==191
def reach(rows,root,keep):
    seen = todo = 1<<root
    while todo:
        t = todo & -todo
        todo ^= t
        add = rows[t.bit_length()-1] & keep & ~seen
        todo |= add
        seen |= add
    return seen

solver = Solver(name='g4',bootstrap_with=C)
learned = set()
def test(req,secs):
    deadline = min(start+273,monotonic()+secs)
    asm = [x if i in req else -x for i,x in enumerate(gates)]
    while monotonic()<deadline:
        solver.conf_budget(1800)
        ans = solver.solve_limited(assumptions=asm)
        if ans is None:
            continue
        if not ans:
            print(req,"UNSAT; cumulative added deletion cuts",len(learned),flush=True)
            return "UNSAT"
        pos = set(x for x in solver.get_model() if x>0)
        arcs = H+[e for e,x in E.items() if x in pos]
        rows,rev = [0]*19,[0]*19
        for a,b in arcs:
            rows[a] |= 1<<b
            rev[b] |= 1<<a
        assert [(a.bit_count(),b.bit_count()) for a,b in zip(rows,rev)] == [(3,4)]*8+[(4,3)]*8+[(4,4)]*3
        cuts = set()
        for s in deleted:
            keep = ALL^s
            root = (keep & -keep).bit_length()-1
            r,t = reach(rows,root,keep),reach(rev,root,keep)
            if r!=keep: cuts.add((r,keep^r))
            if t!=keep: cuts.add((keep^t,t))
        if cuts:
            old = len(learned)
            for u,w in cuts:
                assert not any((u>>a)&(w>>b)&1 for a,b in H)
                cl = tuple(x for (a,b),x in E.items() if (u>>a)&(w>>b)&1)
                if cl not in learned:
                    solver.add_clause(list(cl))
                    learned.add(cl)
            assert len(learned)>old
            continue
        cert = {}
        for a,b in arcs:
            rows[a] ^= 1<<b
            for s in deleted:
                if s & ((1<<a)|(1<<b)): continue
                r = reach(rows,a,ALL^s)
                if not ((r>>b)&1):
                    cert[a,b] = (s,r)
                    break
            rows[a] ^= 1<<b
        crit = [i for i,e in enumerate(H) if e in cert]
        assert set(req)<=set(crit) and len(cert)==48+len(crit)
        print(req,"SAT; 191/191 strong; heavy critical indices",crit,
              "A source",[i for i in I if P[i] in pos],"B sink",[i for i in I if Q[i] in pos],
              "row masks",rows,"B->A certificates (index,S,U)",
              [(i,*cert[H[i]]) for i in crit if i<4],flush=True)
        if len(crit)==20:
            print("FULL CERTIFICATE (u,v,S,U)",[(a,b,*cert[a,b]) for a,b in sorted(cert)],flush=True)
        return "SAT"
    print(req,"UNKNOWN (time budget)",flush=True)
    return "UNKNOWN"

# The label permutation (0 1)(2 5)(3 6)(4 7), with z1,z2 swapped,
# acts as (0 1)(2 3) on the four arcs. Converse with A,B exchanged
# acts as (0 2)(1 3). The generated group is transitive on triples
# and singles; each triple contains a representative of every pair orbit.
pairs = [(0,1),(0,2),(0,3)]
results = [test(p,49) for p in pairs]
if "UNSAT" in results:
    print("All triples impossible by pair orbits.",flush=True)
else:
    test((0,1,2),90)
if "SAT" not in results:
    test((0,),min(58,max(0,start+273-monotonic())))
solver.delete()
```
