```python
from itertools import combinations
from threading import Timer
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Glucose4

# Extend the same deletion-order search to petals with 4+5 and 5+5
# private vertices, and independently recheck the 4+4 zero-joint result.
# No restriction on starting private arcs: the complete petal covers
# every terminal graph by scanning its absent arcs first.
def setup(t):
    V = tuple(range(3+t))
    H, P = V[:3], V[3:]
    E = [(x,y) for x in V for y in V if x != y and (x >= 3 or y >= 3)]
    z = {e:i+1 for i,e in enumerate(E)}
    cuts = []
    # With a protected hub clique, at least one shore of every failed
    # directed cut is entirely private. Test each such shore in both
    # directions against every two deletions outside it.
    for size in range(2,t+1):
        for U in combinations(P,size):
            outside = [v for v in V if v not in U]
            for i,j in combinations(outside,2):
                W = [v for v in outside if v not in (i,j)]
                cuts.append([z[x,y] for x in U for y in W])
                cuts.append([z[y,x] for x in U for y in W])
    return V,H,P,E,z,cuts

def encode(base,a,b,q):
    V,H,P,E,z,cuts = base
    A, B = P[:a], P[a:]
    assert len(B)==b
    pool = IDPool(start_from=len(E)+1)
    f = cuts.copy()
    def upper(ls,k):
        if k<0:
            f.append([])
        elif k<len(ls):
            f.extend(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def lower(ls,k): upper([-x for x in ls],len(ls)-k)
    def eq(ls,k): lower(ls,k); upper(ls,k)
    out = {v:[z[x,y] for x,y in E if x==v] for v in V}
    inc = {v:[z[x,y] for x,y in E if y==v] for v in V}
    for v in A:
        lower(out[v],4); eq(inc[v],3)
    for v in B:
        eq(out[v],3); lower(inc[v],4)
    for h in H:
        f.extend([out[h],inc[h]])
    eq([z[x,y] for x in B for y in A],q)
    heavy = [(x,y) for x,y in E if x not in B and y not in A]
    upper([z[e] for e in heavy],a+b)
    upper([z[h,v] for h in H for v in P],b-q)
    upper([z[v,h] for h in H for v in P],a-q)

    # Encode the projected heavy forest differently: order its vertices
    # so each has at most one earlier incident edge, counting multiplicity.
    nodes = (0,)+P
    lt = {(i,j):pool.id() for i,j in combinations(nodes,2)}
    for v in P: f.append([lt[0,v]])
    for i,j,k in combinations(nodes,3):
        f.extend([[-lt[i,j],-lt[j,k],lt[i,k]],
                  [lt[i,j],lt[j,k],-lt[i,k]]])
    earlier = {v:[] for v in nodes}
    for x,y in heavy:
        u,v = sorted((0 if x in H else x, 0 if y in H else y))
        direction = lt[u,v]
        at_u,at_v = pool.id(),pool.id()
        f.extend([[-z[x,y],direction,at_u],[-z[x,y],-direction,at_v]])
        earlier[u].append(at_u); earlier[v].append(at_v)
    for v in nodes: upper(earlier[v],1)

    # For every retained heavy xy, explicitly give a tail shore U and
    # two deleted vertices S, with no remaining exit from U in D-xy-S.
    # All other arcs are critical by a private endpoint of semidegree 3.
    for x,y in heavy:
        active = z[x,y]
        U = [pool.id() for _ in V]
        S = [pool.id() for _ in V]
        f.extend([[-active,U[x]],[-U[y]],[-S[x]],[-S[y]]])
        upper([S[v] for v in V if v not in (x,y)],2)
        for v in V:
            f.extend([[-U[v],-S[v]],[-U[v],active],[-S[v],active]])
        for i in V:
            if i==y: continue
            for j in V:
                if i==j or j==x or (i,j)==(x,y): continue
                clause = [-U[i],U[j],S[j]]
                if (i,j) in z: clause.append(-z[i,j])
                f.append(clause)

    # A lexicographically least relabeling satisfies every transposition.
    order = sorted(E,key=lambda e:(not(e[0] in B and e[1] in A),
                                   not(e[0] in H or e[1] in H),e))
    idx = {e:i for i,e in enumerate(order)}
    for group in (A,B,H):
        for i,j in combinations(group,2):
            def perm(v): return j if v==i else i if v==j else v
            prefix = None
            for e in order:
                g = perm(e[0]),perm(e[1])
                if idx[g]<=idx[e]: continue
                l,r = z[e],z[g]
                cond = [] if prefix is None else [-prefix]
                f.append(cond+[-l,r])
                prefix = pool.id()
                f.extend([cond+[l,r,prefix],cond+[-l,-r,prefix]])
    return f

def reach(rows,x,ban,omit=None):
    seen = todo = 1<<x
    while todo:
        b = todo & -todo; todo ^= b
        v = b.bit_length()-1
        dest = rows[v]
        if omit and v==omit[0]: dest &= ~(1<<omit[1])
        new = dest & ~seen & ~ban
        seen |= new; todo |= new
    return seen

def check(rows):
    n = len(rows)
    full = (1<<n)-1
    ds = [sum(1<<v for v in s) for k in range(3) for s in combinations(range(n),k)]
    for s in ds:
        assert all(reach(rows,v,s)==(full^s) for v in range(n) if not s>>v&1)
    return ds

def report_sat(base,model):
    V,H,P,E,z,cuts = base
    F = [e for e in E if z[e] in model]
    rows = [sum(1<<v for v in V if u!=v and
                ((u in H and v in H) or (u,v) in F)) for u in V]
    ds = check(rows)
    cert = {(x,y):next(s for s in ds if not (s>>x&1 or s>>y&1)
                       and not (reach(rows,x,s,(x,y))>>y&1)) for x,y in F}
    print("local outgoing masks",rows,"order: absent E then retained E, each sorted",
          "retained -> separator mask",sorted(cert.items()),flush=True)
    t = len(P)
    big = [0]*(3+4*t)
    for j in range(4):
        def ren(v): return v if v<3 else v+j*t
        for x,y in F: big[ren(x)] |= 1<<ren(y)
    strong = len(check(big))
    for j in range(4):
        for (x,y),s in cert.items():
            cut = sum(1<<ren(v) for v in V if s>>v&1)
            assert not (reach(big,ren(x),cut,(ren(x),ren(y)))>>ren(y)&1)
    degrees = [(sum(row>>v&1 for row in big),big[v].bit_count()) for v in range(len(big))]
    assert (3,3) not in degrees
    print("verified m=4",len(big),"vertices",4*len(F),"critical arcs",
          strong,"strong deletion sets; degrees",degrees,flush=True)

# For zero joints, write a,b,c for high-out-only, high-in-only, high-both,
# with a<=b by reversal. A rooted heavy forest gives h<=a+b+2c.
# Counting arcs entering low-in and leaving low-out gives
# h>=3+b+4c+q. For t<=10 these inequalities force c=0.
todo = [(t,a,b,c,q) for t in (8,9,10) for a in range(t+1)
        for b in range(a,t+1) for c in range(t+1) for q in range(t+1)
        if a+b+c==t and 3+b+4*c+q<=a+b+2*c]
assert all(c==0 for t,a,b,c,q in todo)
print("zero-joint cases",todo,flush=True)
last,deadline = None,monotonic()+253
for i,(t,a,b,c,q) in enumerate(todo):
    if last!=t:
        base=setup(t); last=t
        print("private size",t,"directed cut clauses",len(base[-1]),flush=True)
    f=encode(base,a,b,q)
    with Glucose4(bootstrap_with=f) as solver:
        left=deadline-monotonic()
        if left<=0:
            print("remaining unresolved",todo[i:],flush=True)
            break
        budget=min(left,max(5.0,1.35*left/(len(todo)-i)))
        timer=Timer(budget,solver.interrupt)
        timer.start()
        try:
            ans=solver.solve_limited(expect_interrupt=True)
        finally:
            timer.cancel(); timer.join()
        print((t,a,b,c,q),{True:"SAT",False:"UNSAT",None:"unresolved"}[ans],
              "conflicts",solver.accum_stats()["conflicts"],flush=True)
        if ans:
            report_sat(base,set(solver.get_model()))
            break
```
