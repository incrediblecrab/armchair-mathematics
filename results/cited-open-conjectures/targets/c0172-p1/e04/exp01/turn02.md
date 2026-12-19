```python
from itertools import combinations, product
from collections import Counter, defaultdict
from random import Random
from time import monotonic
import networkx as nx
from pysat.solvers import Minisat22

def mask(xs):
    return sum(1 << x for x in set(xs))

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def edges(F):
    d = defaultdict(list)
    for i, t in enumerate(F):
        for a, b in combinations(t, 2):
            d[tuple(sorted((a, b)))].append(i)
    return d

def neighbors(n, F):
    N = [set() for _ in range(n)]
    for a, b in edges(F):
        N[a].add(b)
        N[b].add(a)
    return N

def component(v, U, nm):
    q = 1 << v
    seen = q
    while q:
        z = 0
        for a in bits(q):
            z |= nm[a]
        q = z & U & ~seen
        seen |= q
    return seen

words = ((0,1,0,1), (0,1,0,2), (0,1,2,1), (0,1,2,3))
choices = ((0,1,2), (0,1,3), (0,2,3))  # even, odd, odd with poles exchanged with tips
rectangles = [(i, j, mask(4*a+b for a in x for b in y))
              for i, x in enumerate(choices) for j, y in enumerate(choices)]
def names(s):
    return ['ABCD'[p//4] + 'ABCD'[p%4] for p in bits(s)]

class Frame:
    def __init__(self, N, F, left, right):
        self.s = S = Minisat22()
        self.nv = 0
        def var():
            self.nv += 1
            return self.nv
        self.X = X = [[var() for _ in range(4)] for _ in N]
        for row in X:
            S.add_clause(row)
            for x, y in combinations(row, 2):
                S.add_clause([-x, -y])
        self.g, self.u = [], []
        for face in F:
            z = var()
            self.g.append(z)
            for a, b in combinations(face, 2):
                for i in range(4):
                    S.add_clause([-z, -X[a][i], -X[b][i]])
        for ns in N:
            z = var()
            self.u.append(z)
            for bad in combinations(range(4), min(3, len(ns))-1):
                S.add_clause([-z] + [X[a][i] for a in ns for i in range(4) if i not in bad])
        a, x, b, y = right
        for v in (a, b):
            for w in (x, y):
                for i in range(4):
                    S.add_clause([-X[v][i], -X[w][i]])
        def eq(v, w):
            z = var()
            for i in range(4):
                S.add_clause([-X[v][i], -X[w][i], z])
                S.add_clause([-z, -X[v][i], X[w][i]])
            return z
        p, q = eq(a,b), eq(x,y)
        self.typ = [[X[v][c] for v,c in zip(left, words[i])] +
                    [p if j < 2 else -p, q if j % 2 == 0 else -q]
                    for i,j in product(range(4), repeat=2)]
        self.F, self.N, self.left, self.right = F, N, left, right

    def assumptions(self, G, U):
        return [self.g[i] for i in bits(G)] + [self.u[i] for i in bits(U)]

    def support(self, G, U, possible=65535):
        base = self.assumptions(G,U)
        return mask(i for i in bits(possible) if self.s.solve(assumptions=base+self.typ[i]))

    def witness(self, G, U, typ):
        assert self.s.solve(assumptions=self.assumptions(G,U)+self.typ[typ])
        m = set(self.s.get_model())
        c = [next(i for i,z in enumerate(row) if z in m) for row in self.X]
        assert all(len({c[v] for v in self.F[i]}) == 3 for i in bits(G))
        seen = [mask(c[v] for v in ns) for ns in self.N]
        assert all(seen[v].bit_count() >= min(3,len(self.N[v])) for v in bits(U))
        for rim,j in ((self.left,typ//4),(self.right,typ%4)):
            w = tuple(c[v] for v in rim)
            assert all((w[a] == w[b]) == (words[j][a] == words[j][b])
                       for a,b in combinations(range(4),2))
        return ''.join(map(str,c)), [seen[v] for v in bits(U)]

# Attribute the first run's tightest loss to the actual uncovered components.
oldF = [(2,3,4),(1,4,7),(7,10,0),(0,1,7),(9,11,8),(11,9,10),
        (2,4,12),(4,1,12),(11,13,8),(13,11,10),(1,2,14),(12,1,14),
        (2,12,15),(12,14,15),(14,2,15),(16,7,8),(7,16,10),(7,17,6),
        (17,7,4),(17,18,6),(18,5,6),(5,18,4),(18,17,4),(13,19,8),
        (19,16,8),(16,19,10),(19,13,10)]
N = neighbors(20,oldF)
old = Frame(N,oldF,(13,10,19,8),(8,19,10,16))
G = mask([12,13,14,15,16])
U = mask([0,1,3,4,5,6,9,11,17,18])
C = component(0,U,list(map(mask,N)))
print("REPLAY, component/support:",
      [(list(bits(T)),names(old.support(G,T))) for T in (0,C,U^C,U)], flush=True)
old.s.delete()

def disk(n,rng):
    b = rng.randint(n//2+1,n-4)
    q = list(range(b))
    F = []
    while len(q)>3:
        i = rng.randrange(len(q))
        F.append((q[i-1],q[i],q[(i+1)%len(q)]))
        q.pop(i)
    F.append(tuple(q))
    for w in range(b,n):
        if rng.randrange(5):
            D = edges(F)
            e = rng.choice(sorted(e for e,ids in D.items() if len(ids)==2))
            new = []
            for j in D[e]:
                t = F[j]
                i = next(i for i in range(3) if {t[i],t[(i+1)%3]}==set(e))
                a,b1,c = t[i:]+t[:i]
                new.extend(((a,w,c),(w,b1,c)))
            F = [t for j,t in enumerate(F) if j not in D[e]] + new
        else:
            a,d,c = F.pop(rng.randrange(len(F)))
            F.extend(((a,d,w),(d,c,w),(c,a,w)))
    graph = nx.Graph()
    graph.add_edges_from(edges(F))
    if nx.is_chordal(graph):
        return
    autos = nx.algorithms.isomorphism.GraphMatcher(graph,graph).isomorphisms_iter()
    next(autos)
    if next(autos,None) is None:
        return b,F

def geometry(F):
    H = []
    for (a,b),ids in sorted(edges(F).items()):
        if len(ids)!=2:
            continue
        i,j = ids
        t = F[i]
        if t[(t.index(a)+1)%3] != b:
            i,j = j,i
        x, = set(F[j])-{a,b}
        y, = set(F[i])-{a,b}
        H.append(((a,x,b,y),mask(ids)))
    return H

tot, tight_hist, loss_hist = Counter(), Counter(), Counter()
best = None
def process(n, seed, b, F, deadline):
    global best
    rng = Random(seed ^ 9001)
    N = neighbors(n,F)
    nm, fm, H = list(map(mask,N)), list(map(mask,F)), geometry(F)
    allv = (1<<n)-1
    probes = []
    for (left,lf),(right,rf) in combinations(H,2):
        rim = mask(left+right)
        if rim.bit_count()!=8:
            continue
        rem = allv ^ rim
        v = next(bits(rem))
        # A disconnected complement may still leave a connected uncovered set
        # after guarding some vertices; do not prune it here.
        touches = lambda r,T: sum(bool(nm[a]&T) for a in r)
        if min(touches(left,rem),touches(right,rem))<2:
            continue
        gap = int(not any(nm[a] & mask(right) for a in left))
        probes.append((gap, rng.random(),left,lf,right,rf))
    probes.sort()
    # Examine both nearby and separated rims, exhausting guard masks for each pair.
    picks = [p for gap in (0,1) for p in [x for x in probes if x[0]==gap][:4]]
    for gap,_,left,lf,right,rf in picks:
        if monotonic()>deadline:
            return False
        rim = mask(left+right)
        avail = [i for i in range(len(F)) if not (lf|rf)>>i&1]
        dp = {rim:1}
        for i in avail:
            d = dp.copy()
            for cover,w in dp.items():
                z = cover|fm[i]
                if z.bit_count()<=n-8:
                    d[z] = d.get(z,0)+w
            dp = d
        sol = Frame(N,F,left,right)
        local = Counter()
        for cover,w in dp.items():
            U = allv ^ cover
            if component(next(bits(U)),U,nm)!=U:
                continue
            if min(touches(left,U),touches(right,U))<2:
                continue
            G = mask(i for i in avail if not fm[i]&U)
            relaxed = sol.support(G,0)
            s = sol.support(G,U,relaxed)
            rows = {p//4 for p in bits(s)}
            cols = {p%4 for p in bits(s)}
            proj = mask(4*a+d for a in rows for d in cols)
            joint_loss = (relaxed & proj) & ~s
            rectdata = [((s&r).bit_count(), (joint_loss&r).bit_count(),
                         (proj&r).bit_count(), i,j,r) for i,j,r in rectangles]
            width = min(x[0] for x in rectdata)
            if width==0:
                i,j = next((x[3],x[4]) for x in rectdata if x[0]==0)
                print("CANDIDATE. outer",list(range(b)),"bounded triangles",F,
                      "removed face indices",list(bits(lf|rf)),
                      "rims",left,right,"specs",i,j,"(0 even,1 odd,2 rotated odd)",
                      "guard indices",list(bits(G)),"U",list(bits(U)),
                      "relaxed/actual",names(relaxed),names(s),flush=True)
                raise SystemExit
            local.update(profiles=1,guard_masks=w,placements=16*w,
                         separated_profiles=gap,correlated=int(proj!=s),
                         star_joint_loss=int(bool(joint_loss)),
                         singleton=int(width==1),
                         star_joint_singleton=int(any(a==1 and h>0 for a,h,_,_,_,_ in rectdata)))
            tight_hist[width] += 1
            loss_hist[joint_loss.bit_count()] += 1
            # Prefer a singleton actually caused by loss of combinations, not
            # a product whose individual hole projections have simply shrunk.
            a,h,p,i,j,r = min(rectdata,key=lambda x:(x[0],-x[1],-x[2]))
            if h:
                score = (a,-h,-p,-gap,-U.bit_count())
                if best is None or score<best[0]:
                    best = (score,(n,seed,b,F,left,right,G,U,s,relaxed,proj,i,j))
        sol.s.delete()
        tot.update(local)
        tot["completed_pairs"] += 1
        tot["nonempty_pairs"] += int(bool(local))
    return True

start = monotonic()
for z in range(1000):
    seed = 26110300+z
    n = (22,24,23,21)[z%4]
    out = disk(n,Random(seed))
    if out is None:
        continue
    tot["disks_started"] += 1
    if not process(n,seed,*out,start+187):
        break
    if monotonic()>start+187:
        break
print("DISJOINT census",dict(tot),"min distinct parity rectangle sizes",dict(sorted(tight_hist.items())),
      "number of lost joint types with surviving marginals",dict(sorted(loss_hist.items())),flush=True)
if best:
    score,(n,seed,b,F,L,R,G,U,s,rel,pr,i,j) = best
    r = next(r for a,d,r in rectangles if a==i and d==j)
    sol = Frame(neighbors(n,F),F,L,R)
    print("STRONGEST star-dependent correlation: score, seed, outer, F",score,seed,list(range(b)),F,
          "rims",L,R,"guards",list(bits(G)),"connected uncovered",list(bits(U)),
          "relaxed",names(rel),"actual",names(s),"specs",i,j,
          "survivors",names(s&r),flush=True)
    for t in bits(rel&pr&r&~s):
        # Minimum cardinality, not just an inclusion-minimal SAT core.
        for k in range(1,U.bit_count()+1):
            W = next((W for W in combinations(bits(U),k)
                      if not sol.s.solve(assumptions=sol.assumptions(G,mask(W))+sol.typ[t])),None)
            if W is not None:
                break
        print("minimum star certificate for lost type",names(1<<t)[0],k,W)
    t = next(bits(s&r))
    print("surviving frame word and actual open-neighborhood bitmasks in printed U order",
          names(1<<t)[0],sol.witness(G,U,t))
    sol.s.delete()
```
