```python
from itertools import combinations as C, permutations, chain
from collections import Counter, defaultdict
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
    steps = 0
    with Solver(name='m22', bootstrap_with=F) as s:
        for line in chain(proof, ['0']):
            if line.startswith('d'):
                continue
            if steps % 128 == 0 and monotonic() > end:
                return None
            row = list(map(int, line.split()))
            assert row[-1] == 0
            c = row[:-1]
            if s.propagate(assumptions=[-x for x in c])[0]:
                return None
            steps += 1
            if not c:
                return steps
            s.add_clause(c)

# p=18, cut=26. Tabulate the entire ordered high-packet core, projecting
# out only the edges incident with starts or gates. Keep both start positions.
# Universal exclusions from a table are used only after checking exhaustion.
V11 = tuple(range(11))
e11 = {ab:i for i,ab in enumerate(C(V11,2),1)}
def ix(a,b):
    return e11[min(a,b),max(a,b)]
f11 = [[-e11[ab] for ab in C(T,2)] for T in C(V11,3)]
f11 += [[ix(a,f),ix(b,f),ix(b,e),ix(c,e),ix(c,d)] for a,b,c,d,e,f in C(V11,6)]
packets = [tuple(range(4*i,4*i+4)) for i in range(4)]
D = 16
coreB = packets[0][1:] + packets[1][1:] + (D,)
project = tuple(C(coreB,2))
tables = defaultdict(list)
steps = words = 0
for aa in C(range(9),4):
    for d in range(9):
        if d in aa:
            continue
        bb = tuple(i for i in range(9) if i not in aa and i!=d)
        if min(aa)>d or min(bb)>d:
            continue
        physical = dict(zip((*packets[0],*packets[1],D),(*aa,*bb,d)))
        order = tuple(sorted(physical,key=physical.get))
        F = f11.copy()
        F.append([ix(9,10)])
        for G,q,q1 in ((aa,9,10),(bb,10,9)):
            F.extend([-ix(a,b)] for a,b in C((*G,q),2))
            F.extend([ix(a,q1)] for a in G)
            F.append([-ix(d,q)])
        F.extend([ix(a,e),ix(b,e),ix(b,c)] for a,b,c,e in C(range(9),4)
                 if a not in (min(aa),min(bb)))
        ids = [ix(physical[a],physical[b]) for a,b in project]
        blocks = []
        with Solver(name='g4',bootstrap_with=F) as s:
            while s.solve():
                pos = set(v for v in s.get_model() if v>0)
                mask = sum(1<<i for i,v in enumerate(ids) if v in pos)
                tables[mask].append(order)
                block = [-v if v in pos else v for v in ids]
                s.add_clause(block)
                blocks.append(block)
        F += blocks
        with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
            assert s.solve() is False
            k = rup(F,s.get_proof(),8)
            assert k is not None
            steps += k
        words += bool(blocks)
print("high core: feasible words",words,"distinct ordered-triple graph masks",len(tables),
      "word/mask cells",sum(map(len,tables.values())),"RUP additions",steps,
      "orders per mask histogram",dict(Counter(map(len,tables.values()))),flush=True)

# The four extras are all blue to BOTH low gates, by the checked d=1
# obstruction from turn 7 applied to each low gate. Among the extras
# there is a red pair: otherwise the four plus a low gate form a blue
# K5 in the suffix, whose largest vertex has a blue prefix neighbour,
# extending it to a blue AP6. Nor can three extras be a red triangle:
# their three degree-3 blue columns miss >=4 common red nonstarts.
# Thus there are only six possible unlabelled extra graphs.
def shape(T,edge_list):
    return {tuple(sorted((T[a],T[b]))) for a,b in edge_list}
shapes = [
    ('red-pair projection',2,[(0,1)]),
    ('one edge',4,[(0,1)]),
    ('matching',4,[(0,1),(2,3)]),
    ('two adjacent',4,[(0,1),(1,2)]),
    ('path',4,[(0,1),(1,2),(2,3)]),
    ('star',4,[(0,1),(0,2),(0,3)]),
    ('cycle',4,[(0,1),(1,2),(2,3),(3,0)])]

def build(nx, edge_list):
    P = tuple(range(17))
    S = tuple(g[0] for g in packets)
    B = tuple(b for b in P if b not in S)
    Q = (17,18,19,20)  # high pair in physical order, then low pair likewise
    X = tuple(range(21,21+nx))
    U = Q+X
    V = P+U
    xr = shape(X,edge_list)
    F = []
    top = 0
    def new():
        nonlocal top
        top += 1
        return top
    def neg(x):
        return not x if type(x) is bool else -x
    def add(*xs):
        if not any(x is True for x in xs):
            F.append([x for x in xs if x is not False])
    def cap(xs,k,guard=False):
        nonlocal top
        xs=list(xs)
        k-=sum(v is True for v in xs)
        xs=[v for v in xs if type(v) is not bool]
        if k<0:
            add(guard)
        elif k<len(xs):
            cf=CardEnc.atmost(xs,bound=k,top_id=top,encoding=EncType.seqcounter)
            top=max(top,cf.nv)
            for c in cf.clauses:
                add(guard,*c)
    E = {}
    O = {}
    def fix(a,b,v):
        assert (a,b) not in E or E[a,b]==v
        E[a,b]=E[b,a]=v
    def earlier(a,b):
        O[a,b],O[b,a]=True,False
    for i,(G,q) in enumerate(zip(packets,Q)):
        for a,b in C(G+(q,),2):
            fix(a,b,False)
        for t in Q:
            if t!=q:
                for a in G:
                    fix(a,t,True)
        fix(D,q,i>=2)
        for a,b in C(G,2):
            earlier(a,b)
        if i<2:
            earlier(G[0],D)
    for a,b in C(Q,2):
        fix(a,b,True)
    for x in X:
        for q in Q[2:]:
            fix(x,q,False)
    for a,b in C(X,2):
        fix(a,b,(a,b) in xr)
    for a in P:
        for b in U:
            earlier(a,b)
    earlier(Q[0],Q[1])
    earlier(Q[2],Q[3])
    for a,b in C(V,2):
        if (a,b) not in E:
            E[a,b]=E[b,a]=new()
        if (a,b) not in O:
            v=new()
            O[a,b],O[b,a]=v,-v
    for a,b,c in C(V,3):
        add(neg(O[a,b]),neg(O[b,c]),O[a,c])
        add(O[a,b],O[b,c],neg(O[a,c]))

    # Canonical labelling of extras only under automorphisms of their
    # prescribed graph. This does not assume an order of inequivalent roles.
    autos=[dict(zip(X,z)) for z in permutations(X)
           if {tuple(sorted((z[X.index(a)],z[X.index(b)]))) for a,b in xr}==xr]
    for z in permutations(X):
        if z!=min(tuple(g[a] for a in z) for g in autos):
            add(*(neg(O[a,b]) for a,b in zip(z,z[1:])))

    for T in C(V,5):
        add(*(neg(E[a,b]) for a,b in C(T,2)))
    for T in C(U,5):
        add(*(E[a,b] for a,b in C(T,2)))
    for T in C(U,4):
        guard=[neg(E[a,b]) for a,b in C(T,2)]
        if True in guard:
            continue
        for u in U:
            if u not in T:
                add(*guard,*(O[t,u] for t in T))
    for x in X:
        cap([neg(E[b,x]) for b in B],3)
        cap([E[b,x] for b in B],10)
        cap([neg(E[a,x]) for a in S],1)
        for a in S:
            for b in P:
                if a!=b:
                    add(E[a,x],E[b,x],O[a,b])

    # In any red pair of degree-3 columns the thirteen nonstarts
    # include exactly seven common red neighbours. That seven-set
    # is red-K3-free and AP4-free, hence minimum blue degree 3
    # and at most 11 blue edges. In particular every degree is 3 or 4.
    for u,v in xr:
        for b in B:
            add(E[b,u],E[b,v])
        common={}
        for b in B:
            z=common[b]=new()
            add(-z,E[b,u]); add(-z,E[b,v]); add(z,neg(E[b,u]),neg(E[b,v]))
        for b in B:
            hits=[]
            for c in B:
                if c==b:
                    continue
                z=new()
                add(-z,common[c]); add(-z,neg(E[b,c]))
                add(z,-common[c],E[b,c])
                hits.append(z)
            cap(hits,4,-common[b])
            cap([-z for z in hits],len(hits)-3,-common[b])

    choices=[]
    for mask,ords in tables.items():
        h=new()
        choices.append(h)
        for i,(a,b) in enumerate(project):
            add(-h,E[a,b] if (mask>>i)&1 else neg(E[a,b]))
        children=[]
        for z in ords:
            w=new()
            children.append(w)
            for a,b in zip(z,z[1:]):
                add(-w,O[a,b])
        add(-h,*children)
    add(*choices)

    # Exact AP6 test in variable physical order: given a blue be,ce
    # with b<c<e we need both cd with c<d<e and af,bf with a<b,e<f.
    pairs=[(a,b) for a,b in permutations(V,2) if O[a,b] is not False]
    L={ab:new() for ab in pairs}
    I={ab:new() for ab in pairs}
    Y={ab:new() for ab in pairs}
    for b,e in pairs:
        for a in V:
            if a==b or a==e:
                continue
            add(neg(O[a,b]),E[a,e],L[b,e])
            add(neg(O[b,a]),neg(O[a,e]),E[b,a],I[b,e])
            if (b,a) in L:
                add(neg(O[e,a]),E[b,a],-L[b,a],Y[b,e])
    for b,c,e in permutations(V,3):
        if O[b,c] is False or (c,e) not in I or (b,e) not in Y:
            continue
        wedge=(neg(O[b,c]),neg(O[c,e]),E[b,e],E[c,e],-I[c,e])
        add(*wedge,-Y[b,e])
        if b in B and e in P:
            add(*wedge)
    return F,E,O,V

def verify(data,model):
    F,E,O,V=data
    pos=set(v for v in model if v>0)
    def val(v):
        return v if type(v) is bool else (v in pos if v>0 else -v not in pos)
    order=sorted(V,key=lambda b:sum(val(O[a,b]) for a in V if a!=b))
    r=lambda a,b:val(E[a,b])
    k5=sum(all(r(a,b) for a,b in C(T,2)) for T in C(order,5))
    ap6=sum(not any(r(i,j) for i,j in ((a,f),(b,f),(b,e),(c,e),(c,d)))
            for a,b,c,d,e,f in C(order,6))
    assert (k5,ap6)==(0,0)
    mask=sum(1<<i for i,(a,b) in enumerate(C(order,2)) if r(a,b))
    return order,hex(mask),k5,ap6

for name,nx,g in shapes:
    if monotonic()-begin>257:
        break
    data=build(nx,g)
    F=data[0]
    with Solver(name='g4',bootstrap_with=F,with_proof=True) as s:
        ans=limited(s,min(24 if nx==2 else 22,max(.1,260-(monotonic()-begin))))
        if ans is True:
            print(name,"verified on",21+nx,"vertices",verify(data,s.get_model()),flush=True)
            if nx==4:
                break
        elif ans is False:
            k=rup(F,s.get_proof(),min(16,max(.1,275-(monotonic()-begin))))
            print(name,"UNSAT; checked RUP additions",k,flush=True)
            if nx==2 and k is not None:
                print("All cut=26 placements excluded by the necessary red pair.",flush=True)
                break
        else:
            print(name,"unknown; conflicts",s.accum_stats()['conflicts'],
                  "elapsed",round(monotonic()-begin,1),flush=True)
```
