```python
import json
from collections import Counter, defaultdict
from itertools import combinations
from threading import Timer
from pysat.formula import IDPool
from pysat.solvers import Glucose4

with open("/tmp/shore15_independent_0dbo8dth.json") as f:
    forests = json.load(f)

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def tr(F,s):
    return [sum(1<<i for i,row in enumerate(F) if row>>j&1) for j in range(s)]

def shores(F,s):
    r = len(F)
    # No interval, twin, component-size, or size-three filter.
    for I in range(1,1<<r):
        N = dup = 0
        for i in bits(I):
            dup |= N & F[i]
            N |= F[i]
        t,j = I.bit_count(),N.bit_count()
        l = t+3-j
        if not (t <= l <= r):
            continue
        if any(F[i].bit_count()+l<5 for i in bits(I)):
            continue
        for i in bits(I):
            for y in bits(F[i] & ~dup):
                J = (((1<<s)-1)^N) | (1<<y)
                yield (i,y),(I,J,0,r-l)

def test(F,s):
    r=len(F)
    T=tr(F,s)
    E=[(i,j) for i in range(r) for j in bits(F[i])]
    pool=IDPool()
    C=[]
    def exact(X,k,gate=None):
        prefix=[] if gate is None else [-gate]
        for group in combinations(X,k+1):
            C.append(prefix+[-v for v in group])
        for group in combinations(X,len(X)-k+1):
            C.append(prefix+list(group))
    def lower(X,k):
        if k>0:
            for group in combinations(X,len(X)-k+1):
                C.append(list(group))

    # Mixed block A is indexed by high row and low column;
    # B is indexed by high column and low row. All cuts use these SAME blocks.
    blocks=[]
    matching=[]
    for n,H in ((r,F),(s,T)):
        A=[[pool.id() for j in range(n)] for i in range(n)]
        P=[[pool.id() for j in range(n)] for i in range(n)]
        for j in range(n):
            exact([A[i][j] for i in range(n)],4-int(j<3))
            exact([P[i][j] for i in range(n)],1)
        for i in range(n):
            lower(A[i],5-H[i].bit_count())
            exact(P[i],1)
            for j in range(n):
                C.append([-P[i][j],A[i][j]])
        blocks.append(A)
        matching.append(P)
    A,B=blocks
    # Sparse matrix of (column, literal); literal 0 denotes a constant 1.
    rows=[[] for _ in range(15)]
    for i,j in E:
        rows[i].append((j,0))
    for i in range(r):
        rows[i].extend((s+j,A[i][j]) for j in range(r))
    for i in range(s):
        rows[r+i].extend((j,B[j][i]) for j in range(s))
        if i<3:
            rows[r+i].append((s+i,0))
    cols=[[] for _ in range(15)]
    for i,row in enumerate(rows):
        for j,v in row:
            cols[j].append((i,v))

    opts=defaultdict(set)
    for e,o in shores(F,s):
        opts[e].add(o)
    for (j,i),(J,I,b,a) in shores(T,r):
        opts[i,j].add((I,J,a,b))

    Us,Ws,costs={},{},{}
    for e in E:
        x,y=e
        U=Us[e]=[pool.id() for i in range(15)]
        W=Ws[e]=[pool.id() for j in range(15)]
        C.extend([[U[x]],[W[y]]])
        for i,row in enumerate(rows):
            for j,v in row:
                if (i,j)!=e:
                    C.append([-U[i],-W[j]]+([-v] if v else []))

        # In a genuine sole-crossing cut every row outside U must
        # hit W-{y}: adjoining that row to U requires one new neighbor.
        # Both shores have size >=2 since x and y have matrix degree >=5.
        # Apply the same expansion test to columns outside W.
        for mat,side,other,skip in ((rows,U,W,y),(cols,W,U,x)):
            for i,adj in enumerate(mat):
                clause=[side[i]]
                for j,v in adj:
                    if j==skip:
                        continue
                    if v:
                        z=pool.id()
                        C.extend([[-z,v],[-z,other[j]]])
                        clause.append(z)
                    else:
                        clause.append(other[j])
                C.append(clause)

        choices=[]
        groups={}
        cost=costs[e]={}
        for I,J,a,b in opts[e]:
            z=pool.id()
            choices.append(z)
            for i in range(r):
                C.append([-z,U[i] if I>>i&1 else -U[i]])
            for j in range(s):
                C.append([-z,W[j] if J>>j&1 else -W[j]])
            if (a,b) not in groups:
                g=groups[a,b]=pool.id()
                exact(U[r:],a,g)
                exact(W[s:],b,g)
            C.append([-z,groups[a,b]])
            d=J.bit_count()+b-1
            if d not in cost:
                cost[d]=pool.id()
            C.append([-z,cost[d]])
            assert I.bit_count()+J.bit_count()+a+b==13
        C.append(choices)

    # Disjointness for equal heads/tails. The length budgets are redundant
    # consequences: all but the crossing endpoint are distinct matrix zeros.
    for V,idx,n in ((Ws,0,r),(Us,1,s)):
        for v in range(n):
            inc=[e for e in E if e[idx]==v]
            for e,f in combinations(inc,2):
                C.extend([[-a,-b] for a,b in zip(V[e],V[f])])
            lists=[[(d if idx==0 else 11-d,z) for d,z in costs[e].items()] for e in inc]
            if any(not L for L in lists):
                continue
            mins=[min(d for d,z in L) for L in lists]
            def budget(i,used,lits):
                if used+sum(mins[i:])>10:
                    C.append([-w for w in lits])
                elif i<len(lists):
                    for d,z in lists[i]:
                        budget(i+1,used+d,lits+[z])
            budget(0,0,[])

    with Glucose4(bootstrap_with=C) as solver:
        clock=Timer(2.0,solver.interrupt)
        clock.start()
        try:
            ok=solver.solve_limited(expect_interrupt=True)
        finally:
            clock.cancel()
            clock.join()
        if ok is not True:
            return ("UNSAT" if ok is False else "timeout"),None
        M=set(solver.get_model())
        matrix=[sum(1<<j for j,v in row if not v or v in M) for row in rows]
        perm=[None]*15
        for i,P in enumerate(matching[0]):
            perm[i]=s+next(j for j,v in enumerate(P) if v in M)
        for j,P in enumerate(matching[1]):
            perm[r+next(i for i,v in enumerate(P) if v in M)]=j
        assert sorted(perm)==list(range(15))
        D=[sum(1<<j for j in range(15) if i!=j and row>>perm[j]&1)
           for i,row in enumerate(matrix)]
        return "SAT",D

for r,s,h in [(7,8,11),(7,8,12),(6,9,12)]:
    counts=Counter()
    for F in forests[f"{r},{s},{h}"]:
        status,D=test(F,s)
        counts[status]+=1
        if status!="UNSAT":
            print((r,s,h),status,"forest",F,"contracted adjacency masks",D,flush=True)
    print((r,s,h),"common-block SAT results",dict(counts),flush=True)
```
