```python
from itertools import combinations, product
from time import monotonic
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

def triple(ls,k,limit):
    n=sum(ls)
    C=[]; start=0
    for l in ls:
        C.append(tuple(range(start,start+l)));start+=l
    succ=sum((X[1:]+X[:1] for X in C),())
    pred=sum((X[-1:]+X[:-1] for X in C),())
    def e(i,j): return i*n+j+1
    v=n*n
    def new():
        nonlocal v
        v+=1
        return v
    s=Solver(name="cadical195")
    add=s.add_clause
    m=[[0]*n for _ in range(n)]
    for i,j in combinations(range(n),2):
        a,b,c=e(i,j),e(j,i),new()
        m[i][j]=m[j][i]=c
        add([a,b,c]);add([-a,-b]);add([-a,-c]);add([-b,-c])
    for i,j,h in combinations(range(n),3):
        a,b,c=m[i][j],m[i][h],m[j][h]
        add([-a,-b,c]);add([-a,-c,b]);add([-b,-c,a])
    for i in range(n):
        en=CardEnc.atmost([x for x in m[i] if x],k-1,top_id=v,encoding=EncType.seqcounter)
        v=max(v,en.nv)
        for cl in en: add(cl)
        add([e(i,succ[i])])
    # Put A before B, B before C, C before A. Arc reversal lets the
    # three lengths be sorted without losing the opposite cyclic order.
    for t,X in enumerate(C):
        Y=C[(t+1)%3]
        forward=[]
        for i,j in product(X,Y):
            add([-e(j,i),m[pred[i]][succ[j]]])
            add([-e(i,succ[j]),-e(j,succ[i])])
            z=new(); forward.append(z)
            add([-z,e(i,j)]);add([-z,e(succ[i],pred[j])])
            if t==0 and i==X[0] and j==Y[0]:
                add([z])
        add(forward)
        for i,h in combinations(X,2):
            f,r=new(),new()
            add([-f,-r])
            for j in Y:
                add([-e(i,succ[j]),-e(j,succ[h]),f])
                add([-e(h,succ[j]),-e(j,succ[i]),r])
    for a,b,c in product(*C):
        for i,j,l in ((a,b,c),(a,c,b)):
            add([-e(i,succ[j]),-e(j,succ[l]),-e(l,succ[i])])
    # Exact separation oracle for a factor with one OR TWO cycles. A
    # nonspanning cycle cut is valid for Hamiltonicity only. Here, if
    # 3+ cycles occur, retain the valid disjunction that forbids keeping
    # *three* of them simultaneously in a factor with <=2 cycles.
    h=Solver(name="cadical195")
    for i in range(n):
        for row in ([e(i,j) for j in range(n) if i!=j],
                    [e(j,i) for j in range(n) if i!=j]):
            h.add_clause(row)
            for x,y in combinations(row,2): h.add_clause([-x,-y])
    def improve(M):
        ban=[-e(i,j) for i in range(n) for j in range(n) if i!=j and e(i,j) not in M]
        # Request a Hamilton cycle first; single-cycle subtour clauses
        # can safely be guarded by an assumption.
        mode=n*n+1
        for sign in (mode,-mode):
            while h.solve(assumptions=[sign]+ban):
                H=set(h.get_model())
                f=[next(j for j in range(n) if j!=i and e(i,j) in H) for i in range(n)]
                seen=set(); cs=[]
                for x in range(n):
                    if x in seen: continue
                    cycle=[]
                    while x not in seen:
                        seen.add(x);cycle.append(x);x=f[x]
                    cs.append(cycle)
                if len(cs)<=2:
                    E=tuple((i,j) for i,j in enumerate(f) if j!=succ[i])
                    assert len(E)>=2
                    return E
                if sign==mode:
                    for L in cs: h.add_clause([-mode]+[-e(i,f[i]) for i in L])
                else:
                    for comb in combinations(cs,3):
                        h.add_clause([-e(i,f[i]) for L in comb for i in L])
        return None
    begin=monotonic(); blocked=0; unknown=0; res=None
    while monotonic()-begin<limit:
        s.conf_budget(30000)
        res=s.solve_limited()
        if res is None:
            unknown+=1; continue
        if not res: break
        E=improve(set(s.get_model()))
        if E is None: break
        # Rotate factor labels independently; every installed blocker is
        # obtained by relabeling a verified improving permutation.
        for u,w,t in product(*(range(l) for l in ls)):
            r=sum((X[d:]+X[:d] for d,X in zip((u,w,t),C)),())
            add([-e(r[x],r[y]) for x,y in E])
        blocked+=1
    print(ls,k,"UNSAT" if res is False else "unresolved",
          "blocker orbits",blocked,"budget-limited calls",unknown,
          "conflicts",s.accum_stats()["conflicts"],"seconds",round(monotonic()-begin,3),flush=True)
    s.delete();h.delete()
for L in ((3,3,3),(3,4,4),(3,3,20),(3,12,15),(4,6,6),(4,4,28),(5,7,9),
          (7,11,12),(10,10,10),(10,13,17),(13,13,14),(3,3,34)):
    triple(L,8,15)
```
