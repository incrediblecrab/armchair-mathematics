```python
from itertools import combinations as C, permutations, chain
from collections import Counter
from threading import Timer
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

begin = monotonic()

def limited(s, sec, assumptions=()):
    timer = Timer(max(.01, sec), s.interrupt)
    timer.daemon = True
    timer.start()
    try:
        return s.solve_limited(assumptions=list(assumptions), expect_interrupt=True)
    finally:
        timer.cancel()
        timer.join()
        s.clear_interrupt()

def rup(F, proof, sec):
    stop = monotonic() + sec
    k = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if k % 128 == 0 and monotonic() > stop:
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

# p=18, cut=26. Fix either of the two degree-3 gates v.
# Retain its red neighbours: three entire four-vertex packets, D, the
# three other gates, and d of the four extra suffix columns red to v.
# This is a K4-free ordered graph, on 16+d vertices. Every retained extra
# column has exactly three blue neighbours among the ten retained nonstarts:
# it cannot share a blue B-neighbour with v (otherwise their common red B
# has >=8 vertices, impossible by K3/AP4). The other low gate W and all
# d extras form a blue clique: a red triangle of degree-3 columns would
# have >=4 common red vertices in B, forcing a blue K4 in AP4-free B.
#
# Encode the physical order, rather than sampling interleavings. Two high
# packets are labelled by increasing order of their gates H,I. The low
# packet is labelled W. Vertices inside each packet are named in physical
# order. Its first vertex is its unique start, since all four see its gate.
def build(d):
    packets = [tuple(range(4*i,4*i+4)) for i in range(3)]
    D = 12
    P = tuple(range(13))
    gates = (13,14,15)
    extras = tuple(range(16,16+d))
    U = gates+extras
    V = P+U
    B = tuple(b for G in packets for b in G[1:])+(D,)
    F = []
    top = 0
    def var():
        nonlocal top
        top += 1
        return top
    def neg(x):
        return not x if type(x) is bool else -x
    def clause(*xs):
        if any(x is True for x in xs):
            return
        F.append([x for x in xs if x is not False])
    def atmost(xs,k):
        nonlocal top
        if k >= len(xs):
            return
        cf = CardEnc.atmost(xs,bound=k,top_id=top,encoding=EncType.seqcounter)
        F.extend(cf.clauses)
        top = max(top,cf.nv)

    fixed = {}
    def fix(a,b,r):
        key=tuple(sorted((a,b)))
        assert key not in fixed or fixed[key]==r
        fixed[key]=r
    for i,G in enumerate(packets):
        for a,b in C(G+(gates[i],),2):
            fix(a,b,False)
        for j,q in enumerate(gates):
            if j!=i:
                for a in G:
                    fix(a,q,True)
        fix(D,gates[i],i==2)
    for a,b in C(gates,2):
        fix(a,b,True)
    for a,b in C((gates[2],)+extras,2):
        fix(a,b,False)

    E={}
    for a,b in C(V,2):
        E[a,b]=E[b,a]=fixed[a,b] if (a,b) in fixed else var()
    for X in C(V,4):
        clause(*(neg(E[a,b]) for a,b in C(X,2)))
    for x in extras:
        atmost([neg(E[b,x]) for b in B],3)
        atmost([E[b,x] for b in B],7)
        atmost([neg(E[G[0],x]) for G in packets],1)
        # Red to v and both high gates would make x a singleton of W.
        # Its five-vertex blue packet could then be extended to a blue K6.
        clause(neg(E[x,gates[0]]),neg(E[x,gates[1]]))

    O = {}
    def force_order(a,b):
        O[a,b],O[b,a]=True,False
    for b in P:
        for q in U:
            force_order(b,q)
    for G in packets:
        for a,b in C(G,2):
            force_order(a,b)
    for G in packets[:2]:
        force_order(G[0],D)
    force_order(gates[0],gates[1])
    for a,b in C(extras,2):
        force_order(a,b)
    for a,b in C(V,2):
        if (a,b) not in O:
            z=var()
            O[a,b],O[b,a]=z,-z
    for a,b,c in C(V,3):
        clause(neg(O[a,b]),neg(O[b,c]),O[a,c])
        clause(O[a,b],O[b,c],neg(O[a,c]))

    # L[b,f] is forced if an earlier a<b sees f in blue.
    # I[c,e] is forced by a blue cd with c<d<e.
    # Y[b,e] is forced by a later f>e with bf blue and L[b,f].
    # A forbidden path exists exactly when a blue wedge be,ce, b<c<e,
    # has both Y[b,e] and I[c,e]. One-way summaries suffice because
    # their minimal truth assignment consists exactly of real witnesses.
    pairs=[(a,b) for a,b in permutations(V,2) if O[a,b] is not False]
    L={ab:var() for ab in pairs}
    I={ab:var() for ab in pairs}
    Y={ab:var() for ab in pairs}
    for b,e in pairs:
        for a in V:
            if a==b or a==e:
                continue
            clause(neg(O[a,b]),E[a,e],L[b,e])
            clause(neg(O[b,a]),neg(O[a,e]),E[b,a],I[b,e])
            if (b,a) in L:
                clause(neg(O[e,a]),E[b,a],-L[b,a],Y[b,e])
    for b,c,e in permutations(V,3):
        if O[b,c] is False or (c,e) not in I or (b,e) not in Y:
            continue
        wedge = (neg(O[b,c]),neg(O[c,e]),E[b,e],E[c,e],-I[c,e])
        clause(*wedge,-Y[b,e])
        if b in B and e in P:
            clause(*wedge)

    # Every seven common red nonstarts of v and a low red neighbour
    # form an extremal K3/AP4-free seven-set. Blue minimum degree >=3
    # (four red neighbours would form a blue K4). These per-vertex
    # implications also apply to W, whose three blue neighbours are fixed.
    for q in (gates[2],)+extras:
        for b in B:
            others=[c for c in B if c!=b and E[c,q] is not False
                    and E[b,c] is not True]
            witnesses=[]
            for c in others:
                z=var()
                clause(-z,E[c,q])
                clause(-z,neg(E[b,c]))
                witnesses.append(z)
            if len(witnesses)<3:
                clause(neg(E[b,q]))
            else:
                cf=CardEnc.atleast(witnesses,bound=3,top_id=top,
                                   encoding=EncType.seqcounter)
                top=max(top,cf.nv)
                for row in cf.clauses:
                    clause(neg(E[b,q]),*row)
    # Transfer the four checked D-incidence types from the 11-core. The
    # six bits index the high triples in increasing order within each.
    bits=[E[D,b] for G in packets[:2] for b in G[1:]]
    for m in set(range(64))-{37,38,44,52}:
        clause(*(z if m>>i&1 else -z for i,z in enumerate(bits)))
    return F,E,O,P,B,U,V

def verify(data,model):
    F,E,O,P,B,U,V=data
    pos={x for x in model if x>0}
    def val(x):
        if type(x) is bool:
            return x
        return x in pos if x>0 else -x not in pos
    order=sorted(V,key=lambda b:sum(val(O[a,b]) for a in V if a!=b))
    r=lambda a,b:val(E[a,b])
    k4=sum(all(r(a,b) for a,b in C(t,2)) for t in C(order,4))
    ap6=sum(not any(r(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(order,6))
    ap4=sum(a in B and not(r(a,e) or r(b,e) or r(b,c))
            for a,b,c,e in C(order[:13],4))
    assert (k4,ap6,ap4)==(0,0,0)
    mask=sum(1<<i for i,(a,b) in enumerate(C(order,2)) if r(a,b))
    return order,hex(mask)

for d in (4,3,2,1,0):
    if monotonic()-begin>242:
        break
    data=build(d)
    F,E,O,P,B,U,V=data
    print("extra low red neighbours",d,"core vertices",len(V),"clauses",len(F),flush=True)
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=limited(s,5)
        if ans is False:
            k=rup(F,s.get_proof(),12)
            print("  all orders UNSAT; checked additions",k,flush=True)
            if k is not None:
                continue
        if ans is True:
            order,mask=verify(data,s.get_model())
            print("  projected SAT; order",order,"red mask",mask,
                  "K4/AP6/nonstart-AP4", (0,0,0),flush=True)
            if d<2:
                continue

    # Cover all orders of the 3+d suffix vertices. A learned assumption
    # core is used to cover more orders only after a fresh proof with the
    # core as ordinary units has been independently checked.
    orders=[]
    for T in permutations(U):
        if T.index(13)>T.index(14) or tuple(x for x in T if x>=16)!=tuple(range(16,16+d)):
            continue
        cube=frozenset(O[a,b] for a,b in C(T,2) if type(O[a,b]) is not bool)
        orders.append((T,cube))
    proofs=[]
    hist=Counter()
    witnesses=[]
    deadline=min(begin+260,monotonic()+(48 if d>=3 else 62))
    with Solver(name='g4',bootstrap_with=F) as s:
        for T,cube in orders:
            if any(core<=cube for core in proofs):
                hist['checked excluded']+=1
                continue
            if monotonic()>deadline:
                hist['not run']+=1
                continue
            ans=limited(s,.55,sorted(cube))
            if ans is None:
                hist['unknown']+=1
            elif ans:
                order,mask=verify(data,s.get_model())
                assert tuple(order[13:])==T
                hist['projected SAT']+=1
                if len(witnesses)<2:
                    witnesses.append((order,mask))
            else:
                core=frozenset(s.get_core() or [])
                F1=F+[[v] for v in sorted(core)]
                with Solver(name='g4',bootstrap_with=F1,with_proof=True) as fresh:
                    ans1=limited(fresh,2)
                    k=rup(F1,fresh.get_proof(),4) if ans1 is False else None
                if k is None:
                    hist['unchecked']+=1
                else:
                    proofs.append(core)
                    hist['checked excluded']+=1
    # A proof found late can cover an earlier timeout.
    covered=[T for T,cube in orders if any(core<=cube for core in proofs)]
    print("  suffix orders",len(orders),"run results",dict(hist),
          "distinct covered after all proofs",len(covered),"first covered",covered[:6],
          "projected witnesses",witnesses,flush=True)
```
