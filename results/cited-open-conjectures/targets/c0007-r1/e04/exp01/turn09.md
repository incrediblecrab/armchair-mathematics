```python
from itertools import combinations as C, product, chain
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

def limited(s, sec):
    t = Timer(max(.01, sec), s.interrupt)
    t.daemon = True
    t.start()
    try:
        return s.solve_limited(expect_interrupt=True)
    finally:
        t.cancel()
        t.join()
        s.clear_interrupt()

def rup(F, proof, sec):
    end = monotonic() + sec
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k % 128 == 0 and monotonic() > end:
                return None
            row = list(map(int, line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            k += 1
            if not c:
                return k
            s.add_clause(c)

# p=18. Call a nonlast suffix column e dirty if some suffix row c
# has blue cd and ce with c<d<e. It cannot contain a retained
# nonrightmost B-entry be: its later retained bf supplies an earlier
# blue af, giving a,f,b,e,c,d. Thus the cut upper bound sharpens to
# 28 - (#extra tagged columns) - (#dirty nonlast columns) - (4-#sinks).
#
# At cut 28 there are no extra tags and no dirty nonlast columns.
# Each red suffix K4 must cover all four starts, so Q is the UNIQUE
# red K4 in the suffix. The first seven suffix vertices form a blue
# forest: each row chooses either no successor or one later successor.
# Enumerate all 7! possibilities exactly. The forest has an independent
# four-set (also follows from bipartiteness), so this set must be Q.
# Check what happens on its three complementary extras.
U = tuple(range(8))
T7 = list(C(range(7),4))
forest_hist = Counter()
by_Q = Counter()
for successors in product(*(tuple(range(i+1,7))+(None,) for i in range(7))):
    blue = {(i,j) for i,j in enumerate(successors) if j is not None}
    cl = [T for T in T7 if not any(ab in blue for ab in C(T,2))]
    assert cl
    forest_hist[len(cl)] += 1
    if len(cl)==1 and 0 in cl[0]:
        Q = cl[0]
        X3 = tuple(i for i in range(7) if i not in Q)
        assert not any(ab in blue for ab in C(X3,2))
        by_Q[Q] += 1
print("Seven-column forest inventory:",sum(forest_hist.values()),
      "histogram by number of red K4:",sorted(forest_hist.items()),
      "unique K4 containing p:",sum(by_Q.values()),
      "placements:",len(by_Q),flush=True)

# The resulting red triple of extras is impossible. All four starts are
# red to it. Its common red neighbours form a blue clique of size <=5,
# so the triple must hit at least 12 of the 13 nonstarts in blue.
# But B--Q uses >=14 edges and the fourth extra needs >=3, leaving <=11.
assert 28-14-3 < 13-(5-4)
print("CUT 28 EXCLUDED for all 35 placements. At cut 27, zero extra tags",
      "and zero dirty nonlast columns are impossible by the same inventory.",flush=True)

# Thus cut 27 has four sinks and exactly one of these two defects:
# one extra tag, or one dirty nonlast column. Also X has no red triangle
# in EITHER case: even with one extra tag a triple of extras has at least
# three common red starts and needs to hit >=11 B, but has <=10 edges.
assert 27-14-3 < 13-(5-3)

class Formula:
    def __init__(self):
        self.F = []
        self.top = 0
    def var(self):
        self.top += 1
        return self.top
    def add(self,*xs):
        if not any(x is True for x in xs):
            self.F.append([x for x in xs if x is not False])
    def cap(self,xs,k,guard=False):
        xs = list(xs)
        k -= sum(v is True for v in xs)
        xs = [v for v in xs if type(v) is not bool]
        if k<0:
            self.add(guard)
        elif k<len(xs):
            cf = CardEnc.atmost(xs,bound=k,top_id=self.top,encoding=EncType.seqcounter)
            self.top = max(self.top,cf.nv)
            for c in cf.clauses:
                self.add(guard,*c)
    def OR(self,xs):
        xs = list(xs)
        if any(x is True for x in xs):
            return True
        xs = [x for x in xs if x is not False]
        if len(xs)<2:
            return xs[0] if xs else False
        z = self.var()
        self.add(-z,*xs)
        for x in xs:
            self.add(neg(x),z)
        return z
    def AND(self,xs):
        return neg(self.OR(neg(x) for x in xs))

def neg(v):
    return not v if type(v) is bool else -v

def build(Q,extra,full):
    # Positive edge literal denotes blue. B is in its actual order.
    # Starts are named by their partner in Q, NOT in physical order.
    h = Formula()
    X = tuple(u for u in U if u not in Q)
    B = tuple(range(-13,0))
    S = tuple(range(-17,-13))
    W = B+U
    V = S+W
    E = {}
    def edge(a,b):
        key = tuple(sorted((a,b)))
        if key not in E:
            E[key] = h.var()
        return E[key]
    for q,r in C(Q,2):
        E[q,r] = False
    for a,q in zip(S,Q):
        for r in Q:
            E[a,r] = (q==r)
    tag = {q:True for q in Q}
    for x in X:
        col = [edge(a,x) for a in S]
        h.cap(col,1)
        tag[x] = h.OR(col)
    h.cap([tag[x] for x in X],extra)
    if extra:
        h.add(*(tag[x] for x in X))

    # All starts must hit each suffix red four-clique. Every suffix
    # column has a blue B-neighbour, so it cannot close a reverse AP5.
    for T in C(U,4):
        notcl = [edge(a,b) for a,b in C(T,2)]
        if 0 not in T:
            h.add(*notcl)
        for a in S:
            h.add(*notcl,*(edge(a,u) for u in T))
    for T in C(X,3):
        h.add(*(edge(a,b) for a,b in C(T,2)))
    for b,c,d,e,f in C(U,5):
        h.add(*(neg(edge(i,j)) for i,j in ((b,f),(b,e),(c,e),(c,d))))

    dirty = {}
    for e in U[:-1]:
        dirty[e] = h.OR(h.AND((edge(c,d),edge(c,e))) for c,d in C(U[:e],2))
    h.cap(dirty.values(),1-extra)
    if not extra:
        h.add(*dirty.values())

    # Three compulsory blue neighbours per column plus at most three
    # surplus edges in total. Signed degree inequalities on red triples:
    # common red B has size <=3 (blue AP4-free); together with common
    # red starts and other common red suffix vertices it has size <=5.
    plus = {u:[h.var() for _ in range(3)] for u in U}
    for u in U:
        for i in (0,1):
            h.add(-plus[u][i+1],plus[u][i])
    h.cap([z for u in U for z in plus[u]],3)
    h.cap([-z for q in Q for z in plus[q]],10)  # >=2 surplus on Q
    for T in C(U,3):
        blue_inside = h.OR(edge(a,b) for a,b in C(T,2))
        surplus = [v for u in T for v in plus[u]]
        h.add(blue_inside,*surplus)
        common = [h.AND(neg(edge(a,u)) for u in T) for a in S+U if a not in T]
        # At least 4-sum(surplus) common red B, since baseline degree sum=9.
        h.cap(common+[-v for v in surplus],10,blue_inside)
    if not full:
        return h.F

    # Full K5 clauses. Keep the original AP6 clauses on W exactly;
    # all suffix placements and all B orders are represented. AP6 clauses
    # involving starts are retained where their role follows from tagging.
    # A model is still a projection because their interleaving isn't fixed.
    for T in C(V,5):
        h.add(*(edge(a,b) for a,b in C(T,2)))
    for a,b,c,d,e,f in C(W,6):
        h.add(*(neg(edge(i,j)) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d))))
    for a,b,c,d in C(B,4):
        h.add(neg(edge(a,d)),neg(edge(b,d)),neg(edge(b,c)))

    sink = {b:neg(h.OR(edge(b,c) for c in B if b<c)) for b in B}
    h.cap(sink.values(),4)
    h.cap([neg(v) for v in sink.values()],9)
    for u in U:
        col = [edge(b,u) for b in B]
        h.cap([neg(v) for v in col],10)
        h.cap(col+[-v for v in plus[u]],6)
    for T in C(U,2):
        h.cap([h.AND(neg(edge(b,u)) for u in T) for b in B],7,edge(*T))
    for T in C(U,3):
        h.cap([h.AND(neg(edge(b,u)) for u in T) for b in B],3,
              h.OR(edge(i,j) for i,j in C(T,2)))

    retained = {}
    for u in U:
        earlier = tag[u]
        for b in B:
            retained[b,u] = h.AND((earlier,edge(b,u)))
            earlier = h.OR((earlier,edge(b,u)))
    for e in U[:-1]:
        above = False
        for b in B:
            # Even a nonretained inner edge be can be used by the path.
            outer = h.OR(retained[b,f] for f in U if f>e)
            active = h.AND((edge(b,e),outer))
            h.add(neg(active),neg(dirty[e]))
            h.add(neg(above),neg(edge(b,e)),sink[b])
            for d in U[:e]:
                h.add(neg(above),neg(edge(b,e)),neg(edge(b,d)))
            above = h.OR((above,active))
    return h.F

branches = [(Q,t) for Q in C(U,4) if Q[0]==0 for t in (0,1)]
todo = []
stats = Counter()
for Q,t in branches:
    F = build(Q,t,False)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans = limited(s,.8)
        k = rup(F,s.get_proof(),2) if ans is False else None
    if k is not None:
        stats[t,'checked excluded'] += 1
    else:
        todo.append((Q,t))
        stats[t,'relaxed SAT' if ans else 'unresolved'] += 1
print("Cut 27, suffix/degree projection by extra tags:",dict(stats),
      "surviving branches (physical gate labels, extra tags):",
      [(tuple(18+i for i in Q),t) for Q,t in todo],flush=True)

verified = []
hist = Counter()
for Q,t in sorted(todo,key=lambda z:(-z[1],z[0])):
    if monotonic()-begin>258:
        break
    F = build(Q,t,True)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans = limited(s,min(4, max(.05,260-(monotonic()-begin))))
        if ans is False:
            k = rup(F,s.get_proof(),min(6,max(.05,270-(monotonic()-begin))))
            if k is not None:
                verified.append((tuple(18+i for i in Q),t,k))
            hist['checked excluded' if k is not None else 'unchecked'] += 1
        else:
            hist['projection SAT' if ans else 'unknown'] += 1
print("Cut 27, ordered B and cut matrix:",dict(hist),"checked exclusions:",verified,
      "untested:",len(todo)-sum(hist.values()),flush=True)
```
