```python
from itertools import combinations as C, permutations, product, chain
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver

begin = monotonic()

def neg(x):
    return not x if type(x) is bool else -x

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
    deadline = monotonic() + sec
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k % 128 == 0 and monotonic() > deadline:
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

# Sink lemma. Suppose an AP4-free B has red clique number <=r and r
# sinks (vertices with no blue neighbour to their right in B). The sinks
# form a red clique. Every nonsink hits at least one sink, necessarily
# to its right. Singletons hitting just z form a blue clique with z:
# joining a red singleton pair to the r-1 other sinks is impossible.
# Thus there are at most two singletons per z. When there are two, the
# earlier one's edge to z is not its shortest right-blue edge. Every
# hit of a multi-hit row except its first hit likewise isn't shortest.
# Such an edge MUST be the first blue edge in its column, or it closes
# a blue AP4. Each sink has just one first slot. Hence |B| <= 3r.
#
# Enumerate all row-neighbourhood multisets allowed by this charge.
# At equality the four sink columns in physical order have 24 profiles.
def sink_profiles(r):
    masks = tuple(range(1, 1 << r))
    hist = Counter()
    best = []
    def visit(i, used, rows):
        if i == len(masks):
            hist[r+len(rows)] += 1
            if len(rows) == 2*r:
                best.append(tuple(rows))
            return
        m = masks[i]
        visit(i+1, used, rows)
        secondary = m ^ (m & -m)
        if secondary:
            if not (secondary & used):
                visit(i+1, used|secondary, rows+[m])
        else:
            visit(i+1, used, rows+[m])
            if not (m & used):
                visit(i+1, used|m, rows+[m,m])
    visit(0,0,[])
    assert max(hist) == 3*r
    return hist,best

for r in (2,3,4):
    hist,profiles = sink_profiles(r)
    print("red clique bound and sink count",r,"max size",max(hist),
          "equality incidence profiles",len(profiles),flush=True)

# If b=13 nonstarts then s<=3 by the sink lemma. Put u=25-b-t,
# t=#prefix starts. Each suffix column needs at least 3 blue B hits.
# Call a degree-3 column low; three lows cannot be a red triangle:
# they miss >=4 common red B, which would have to form a blue K4.
# The clean nonlast suffix columns induce a blue forest (outdegree
# <=1): no clean e can have blue ce,cd with suffix vertices c<d<e.
# At most FOUR clean nonlast columns are low, as five forest vertices
# have an independent triple. With h non-low columns, the cut satisfies
#   3u+h <= cut <= b+s+(u-t)+(4+h).
# This forces t=4; at equality s=3, every high column has degree 4,
# there are no extra tags, and every high column is clean and nonlast.
# Cut 27 therefore has seven clean nonlast columns, excluded by turn 9's
# seven-vertex forest inventory. Cut 28 would need eight clean nonlast
# columns. Cut 26 was already excluded by the checked red-pair projection.
survive = []
for t in range(5):
    u = 12-t
    for h in range(u+1):
        for clean in range(min(u-1,4+h)+1):
            lo = max(3*u+h,14+3*(u-4))
            hi = 13+3+u-t+clean
            if lo<=hi:
                survive.append((t,u,h,clean,lo,hi))
print("13 nonstarts: surviving numerical profiles (t,u,high,clean,lo,hi)",survive)
assert [(t,h,lo) for t,u,h,c,lo,hi in survive] == [(4,2,26),(4,3,27)]
print("With the checked cut-26 exclusion and the cut-27 forest exclusion:",
      "at most 12 nonstarts; p<=17; p=17 requires four starts.",flush=True)

# p=17, four starts, twelve nonstarts. Test the maximum-sink branch
# s=4 using all 24 equality profiles just derived. Each instance covers
# ALL placements of the other three gates and all prefix interleavings.
# First project to the prefix and Q; then test the full 25-vertex problem.
# Physical order is a variable, with the four sinks and four gates
# each named in physical order. The five extras are likewise named in
# physical order, but may be anywhere strictly after the first gate.
def build(profile, nx):
    rows = tuple(range(8))
    Z = tuple(range(8,12))
    B = rows+Z
    S = tuple(range(12,16))
    P = B+S
    Q = tuple(range(16,20))
    X = tuple(range(20,20+nx))
    U = Q+X
    V = P+U
    F = []
    nv = 0
    def var():
        nonlocal nv
        nv += 1
        return nv
    def add(*xs):
        if not any(x is True for x in xs):
            F.append([x for x in xs if x is not False])
    E,O = {},{}
    def fix(a,b,v):
        assert (a,b) not in E or E[a,b] is v
        E[a,b]=E[b,a]=v
    def before(a,b):
        assert (a,b) not in O or O[a,b] is True
        O[a,b],O[b,a]=True,False
    for a,b in C(Z,2):
        fix(a,b,False)
        before(a,b)
    for a,b in C(Q,2):
        fix(a,b,False)
        before(a,b)
    for a,b in C(X,2):
        before(a,b)
    for x in X:
        before(Q[0],x)
    for b in P:
        for u in U:
            before(b,u)
    for i,m in enumerate(profile):
        for j,z in enumerate(Z):
            hit=bool(m & (1<<j))
            fix(i,z,hit)
            if hit:
                before(i,z)
        if i and profile[i-1]==m:
            before(i-1,i)
            fix(i-1,i,True)
    # A row using a sink's first slot precedes EVERY other row hitting
    # that sink, including the primary singleton when the owner is multi.
    for j,z in enumerate(Z):
        single=[i for i,m in enumerate(profile) if m==1<<j]
        multi=[i for i,m in enumerate(profile) if (m^(m&-m)) & (1<<j)]
        owners=multi+(single[:1] if len(single)==2 else [])
        assert len(owners)==1
        b=owners[0]
        for c,m in enumerate(profile):
            if c!=b and m & (1<<j):
                before(b,c)
    for a,q in zip(S,Q):
        for u in Q:
            fix(a,u,u==q)
    for a,b in C(V,2):
        if (a,b) not in E:
            E[a,b]=E[b,a]=var()  # true = blue
        if (a,b) not in O:
            v=var()
            O[a,b],O[b,a]=v,-v
    for a,b,c in C(V,3):
        add(neg(O[a,b]),neg(O[b,c]),O[a,c])
        add(O[a,b],O[b,c],neg(O[a,c]))
    for a,q in zip(S,Q):
        for b in B:
            add(neg(E[b,q]),O[a,b])
    for x in X:
        for a,b in C(S,2):
            add(neg(E[a,x]),neg(E[b,x]))
        for a in S:
            for b in B:
                add(neg(E[a,x]),neg(E[b,x]),O[a,b])
    for T in C(V,5):
        add(*(E[a,b] for a,b in C(T,2)))
    for T in C(U[1:],4):
        add(*(E[a,b] for a,b in C(T,2)))

    # Exact factorization of the original AP6 clauses over every physical
    # order. For b<c<e with be,ce blue, the forbidden continuation needs
    # cd with c<d<e, and bf,af with a<b and e<f.
    pairs=[(a,b) for a,b in permutations(V,2) if O[a,b] is not False]
    L={ab:var() for ab in pairs}
    I={ab:var() for ab in pairs}
    Y={ab:var() for ab in pairs}
    for b,e in pairs:
        for a in V:
            if a==b or a==e:
                continue
            add(neg(O[a,b]),neg(E[a,e]),L[b,e])
            add(neg(O[b,a]),neg(O[a,e]),neg(E[b,a]),I[b,e])
            if (b,a) in L:
                add(neg(O[e,a]),neg(E[b,a]),-L[b,a],Y[b,e])
    for b,c,e in permutations(V,3):
        if O[b,c] is False or (c,e) not in I or (b,e) not in Y:
            continue
        wedge=(neg(O[b,c]),neg(O[c,e]),neg(E[b,e]),neg(E[c,e]),-I[c,e])
        add(*wedge,-Y[b,e])
        if b in B and e in P:
            add(*wedge)
    return F,E,O,V

def verify(data, model):
    F,E,O,V=data
    pos=set(v for v in model if v>0)
    def val(v):
        return v if type(v) is bool else (v in pos if v>0 else -v not in pos)
    order=sorted(V,key=lambda b:sum(val(O[a,b]) for a in V if a!=b))
    blue=lambda a,b:val(E[a,b])
    k5=sum(not any(blue(a,b) for a,b in C(T,2)) for T in C(order,5))
    ap6=sum(all(blue(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(order,6))
    assert (k5,ap6)==(0,0)
    return hex(sum(1<<i for i,(a,b) in enumerate(C(order,2)) if not blue(a,b)))

pending=profiles
for nx in (0,5):
    stats=Counter()
    excluded=[]
    nxt=[]
    sample=None
    for z,profile in enumerate(pending):
        if monotonic()-begin>263:
            nxt.extend(pending[z:])
            break
        data=build(profile,nx)
        F=data[0]
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            ans=limited(s,min(2 if nx==0 else 5, max(.05,265-(monotonic()-begin))))
            if ans is False:
                k=rup(F,s.get_proof(),min(6,max(.05,273-(monotonic()-begin))))
                if k is not None:
                    excluded.append((profile,k))
                    stats['checked excluded']+=1
                    continue
                stats['unchecked']+=1
            elif ans is True:
                mask=verify(data,s.get_model())
                stats['verified SAT']+=1
                if sample is None:
                    sample=(profile,mask)
                if nx==5:
                    print("FULL 25-VERTEX WITNESS",mask,"K5=0 AP6=0",flush=True)
                    raise SystemExit
            else:
                stats['unknown']+=1
        nxt.append(profile)
    print("p=17, four sinks,",20+nx,"vertices:",dict(stats),
          "checked exclusions (row masks, proof additions)",excluded,
          "SAT sample",sample,"unexcluded profiles",len(nxt),flush=True)
    pending=nxt
```
