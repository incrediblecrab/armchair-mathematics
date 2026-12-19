```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, permutations
from time import monotonic
from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Solver

# Ambient order 20, Delta=5: the largest outstanding degree-five
# case has a 14-vertex residual. Search the completed graph, rooted
# instead at its necessary hexagon, to test every vertex's residual.
def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def paths6(A, limit=None):
    out = []
    def walk(p,avail):
        if len(p)==6:
            if p[0]<p[-1]:
                out.append(p)
            return
        i=p[-1]
        for j in bits(A[i]&avail):
            walk(p+(j,),avail & ~A[i])
            if limit and len(out)>=limit:
                return
    for i in range(len(A)):
        walk((i,),((1<<len(A))-1)^(1<<i))
        if limit and len(out)>=limit:
            break
    return out

def ext(A,m):
    n=len(A)
    return tuple(a|(((m>>i)&1)<<n) for i,a in enumerate(A))+(m,)

def components(A,m):
    while m:
        c=f=m&-m
        while f:
            u=0
            for i in bits(f):
                u|=A[i]
            f=u&m&~c
            c|=f
        yield c
        m^=c

# Exact restricted game. Return the entire greatest fixed point, including
# the zero-start openings; all placements allow repetitions and passes.
def game(A,H,k):
    from itertools import product
    B=[a|1<<i for i,a in enumerate(A)]
    C=list(combinations_with_replacement(range(len(A)),k))
    idx={c:i for i,c in enumerate(C)}
    moves=[]
    S=[]
    for c in C:
        m=H
        for i in c:
            m &= ~B[i]
        S.append(m)
        moves.append({idx[tuple(sorted(d))] for d in product(*(bits(B[i]) for i in c))})
    while True:
        reach=[]
        for m in S:
            u=0
            for r in bits(m):
                u|=B[r]
            reach.append(u)
        T=[]
        for m,ds in zip(S,moves):
            for d in ds:
                m &= reach[d]
                if not m:
                    break
            T.append(m)
        if T==S:
            return S
        S=T

# With one guard held at v, a confined component H must defeat two
# mobile cops. A second stationary guard suffices if its removal leaves
# only dismantlable components. This fast preliminary test is exact as
# a sufficient cop strategy, not used as a sufficient evasion test.
def dismantles(A,m):
    while m & (m-1):
        for i in bits(m):
            if any(not ((A[i]|1<<i)&m&~(A[j]|1<<j)) for j in bits(A[i]&m)):
                m^=1<<i
                break
        else:
            return False
    return True

def passes_vertex(A,v):
    full=(1<<len(A))-1
    for H in components(A, full & ~(A[v]|1<<v)):
        if H.bit_count()<10:
            continue
        if any(all(dismantles(A,c) for c in components(A,H & ~(A[x]|1<<x)))
               for x in range(len(A))):
            continue
        # The cops are unrestricted; confine only the robber.
        if all(game(A,H,2)):
            return True
    return False

C=tuple((1<<((i-1)%6))|(1<<((i+1)%6)) for i in range(6))
FAMS=((1,()),(2,((0,1),)),(3,((0,1),(1,2))),
      (3,tuple(combinations(range(3),2))),(4,tuple(combinations(range(4),2))),
      (5,tuple(combinations(range(5),2))))
def shapes(rem,i=0):
    if not rem:
        yield ()
    for j in range(i,len(FAMS)):
        h,_=FAMS[j]
        if h<=rem:
            for tail in shapes(rem-h,j):
                yield (j,)+tail

def base(shape):
    A=list(C)
    for t in shape:
        h,edges=FAMS[t]
        p=len(A)
        A.extend([0]*h)
        for i,j in edges:
            A[p+i]|=1<<(p+j)
            A[p+j]|=1<<(p+i)
    return tuple(A)

@lru_cache(None)
def endpoint(A,m):
    G=ext(A,m)
    def walk(i,av):
        return 1+max((walk(j,av&~G[i]) for j in bits(G[i]&av)),default=0)
    return walk(len(A),(1<<len(A))-1)

cycletypes=[m for m in range(1,64) if m.bit_count()<=5 and not paths6(ext(C,m),1)]
dihedral=[[sum(1<<((a+s*i)%6) for i in bits(m)) for m in range(64)]
          for s in (-1,1) for a in range(6)]
@lru_cache(None)
def jointype(t,m):
    h,edges=FAMS[t]
    A=[0]*h
    for i,j in edges:
        A[i]|=1<<j
        A[j]|=1<<i
    return endpoint(tuple(A),m)

def allowed(K,shape):
    # Deleting x separates the old graph into C6 and the components of
    # J. A path through x either lies on one side or concatenates two
    # rooted paths, so the two greatest rooted orders must sum to <=6.
    h=len(K)
    opts=[]
    for m in cycletypes:
        w=m.bit_count()
        for k in range(min(5-w,h-6)+1):
            for ss in combinations(range(6,h),k):
                z=sum(1<<i for i in ss)
                orders=[endpoint(C,m)]
                off=6
                for t in shape:
                    n=FAMS[t][0]
                    s=(z>>off)&((1<<n)-1)
                    if s:
                        orders.append(jointype(t,s))
                    off+=n
                orders.sort(reverse=True)
                if len(orders)>1 and orders[0]+orders[1]>6:
                    continue
                opts.append(m|z)
    return opts

def case(q,shape,deadline,stats):
    n=20
    K=base(shape)
    h=len(K)
    X=list(range(h,n))
    assert len(X)==q
    # Every singleton in J needs two neighbors. Every clique vertex in
    # a nonsingleton clique needs a distinguishing attachment. In P3
    # the two endpoints also each need one.
    need=2*shape.count(0)+sum((2 if t==2 else FAMS[t][0]) for t in shape if t!=0)
    if 2*q+need>5*q or 2*q>18:
        return "incidences"
    opts=allowed(K,shape)
    pool=IDPool()
    tr=pool.id()
    solver=Solver(name="g4",bootstrap_with=[[tr]])
    def add(*ls):
        if tr not in ls:
            solver.add_clause([l for l in ls if l!=-tr])
    def atmost(ls,k):
        if k<0:
            add()
        elif len(ls)>k:
            solver.append_formula(CardEnc.atmost(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def atleast(ls,k):
        if k>len(ls):
            add()
        elif k>0:
            solver.append_formula(CardEnc.atleast(ls,k,vpool=pool,encoding=EncType.seqcounter).clauses)
    def both(a,b):
        if -tr in (a,b) or a==-b:
            return -tr
        if a==tr or a==b:
            return b
        if b==tr:
            return a
        w=pool.id()
        add(-w,a)
        add(-w,b)
        return w
    def lex(a,b):
        # a <= b lexicographically
        p=tr
        for x,y in zip(a,b):
            add(-p,-x,y)
            t=pool.id()
            add(-p,-x,-y,t)
            add(-p,x,y,t)
            p=t
    E=[[-tr]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a=(tr if K[i]>>j&1 else -tr) if j<h else pool.id()
        E[i][j]=E[j][i]=a
    with solver:
        for i,row in enumerate(E):
            ls=[l for l in row if abs(l)!=tr]
            atmost(ls,5-row.count(tr))
            atleast(ls,2-row.count(tr))
        # Column domains encoded by a trie. No q*|opts|*h table.
        perm=list(range(5,-1,-1))+list(range(h-1,5,-1))
        def domain(x):
            valid=(opts if x!=X[0] else
                   [m for m in opts if (m&63)==min(p[m&63] for p in dihedral)])
            vals={sum(((m>>i)&1)<<j for j,i in enumerate(perm)) for m in valid}
            def rec(j,vs,block):
                if not vs:
                    add(*block)
                elif j<len(perm) and len(vs)!=(1<<(len(perm)-j)):
                    l=E[x][perm[j]]
                    rec(j+1,{a>>1 for a in vs if not a&1},block+[l])
                    rec(j+1,{a>>1 for a in vs if a&1},block+[-l])
            rec(0,vals,[])
        for x in X:
            domain(x)
        for x,y in zip(X,X[1:]):
            lex([E[x][i] for i in perm],[E[y][i] for i in perm])
        # Each component must be reached, and no ambient fold is possible.
        for c in components(K,((1<<h)-1)^63):
            add(*(E[x][i] for x in X for i in bits(c)))
        for i in range(n):
            for j in range(n):
                if i!=j:
                    add(*(both(E[i][r],-E[j][r]) for r in range(n) if r not in (i,j)))
        # Every three distinct cops admit a start outside their neighborhoods.
        for c in combinations(range(n),3):
            choices=[]
            for r in range(n):
                if r in c or any(E[i][r]==tr for i in c):
                    continue
                ls=[-E[i][r] for i in c if E[i][r]!=-tr]
                if not ls:
                    choices=[tr]
                    break
                a=ls[0]
                for b in ls[1:]:
                    a=both(a,b)
                choices.append(a)
            add(*choices)
        while monotonic()<deadline:
            solver.conf_budget(350)
            ans=solver.solve_limited()
            if ans is None:
                continue
            if not ans:
                return "UNSAT"
            model=set(solver.get_model())
            A=tuple(sum(1<<j for j,l in enumerate(row) if l in model) for row in E)
            paths=paths6(A,96)
            if paths:
                stats["models with paths"]+=1
                for p in paths:
                    add(*(E[p[i]][p[j]]*(-1 if j==i+1 else 1)
                          for i,j in combinations(range(6),2)))
                continue
            stats["P6-free completed models"]+=1
            if all(passes_vertex(A,v) for v in sorted(range(n),key=lambda i:-A[i].bit_count())):
                print("ALL-ROOT SURVIVOR adjacency masks:",A,flush=True)
                S=game(A,(1<<n)-1,3)
                print("Three-cop fixed point: states/openings/total/min",
                      sum(m.bit_count() for m in S),sum(map(bool,S)),len(S),
                      min(map(int.bit_count,S)),flush=True)
                if all(S):
                    return "COUNTEREXAMPLE"
            else:
                stats["failed guarded-component test"]+=1
            add(*(-l if l in model else l for i,j in combinations(range(n),2)
                  if abs(l:=E[i][j])!=tr))
    return "budget"

# Concentrate first on the least expensive topologies. Print outstanding
# identifiers explicitly; no timed-out branch is treated as exhausted.
start=monotonic()
todo=[]
for q in range(1,10):
    for shape in shapes(14-q):
        todo.append((q,shape))
todo.sort(key=lambda t:(t[0],-sum(x*x for x in t[1]),t[1]))
stats=Counter()
out=defaultdict(Counter)
pending=[]
for i,(q,shape) in enumerate(todo):
    if monotonic()-start>257:
        pending.extend(todo[i:])
        break
    status=case(q,shape,min(start+258,monotonic()+0.55),stats)
    out[q][status]+=1
    if status=="budget":
        pending.append((q,shape))
    if status=="COUNTEREXAMPLE":
        break
print("Order 20, degree <=5, rooted hexagon and no folds. Shapes per q:",
      dict(Counter(q for q,_ in todo)))
print("Results by q:",{q:dict(c) for q,c in out.items()},"model tests:",dict(stats))
print("Unfinished by q:",dict(Counter(q for q,_ in pending)),
      "first 20 (q, component-type tuple):",pending[:20],flush=True)
```
