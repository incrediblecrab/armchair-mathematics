```python
from itertools import combinations, product
from collections import Counter

# Independent audit for s>=4: first ignore edges INSIDE the available
# columns altogether (use common-neighbor counts, not clique numbers).
# Record precisely which profiles actually need the clique constraint.
def audit():
    stage = Counter()
    residual = []
    for A,B,H,e in product(range(7),range(7),range(7),range(2)):
        c = 2+A+B+H
        if A<B or c<6:
            continue
        E = [(0,i) for i in range(2,2+A)]
        E += [(1,i) for i in range(2+A,2+A+B)]
        E += [(j,i) for j in (0,1) for i in range(2+A+B,c)]
        E += [(0,1)]*e
        N = [set() for _ in range(c)]
        for i,j in E:
            N[i].add(j)
            N[j].add(i)
        if not all(N) or min(map(len,N))==0 or max(map(len,N))>6:
            continue
        if any(len(z)==len(E) for z in N):
            continue
        T = [frozenset(z) for z in combinations(range(c),2)
             if all(i in z or j in z for i,j in E)]
        R = len(N[0])
        assert R==max(map(len,N)) and R>=2 and all(0 in t for t in T)
        S = sorted({frozenset(),*T,*(frozenset({i}) for t in T for i in t)},
                   key=lambda M:(len(M),sorted(M)))
        K = 2*len(E)-4
        stage[R,"shapes"] += 1
        req = [{i:max(0,len(M|N[i])-2) for i in M} for M in S]
        L = [max([len(M),*v.values()]) for M,v in zip(S,req)]
        cost = [l+2-2*len(M) for l,M in zip(L,S)]
        r = [max(0,*[len(N[i]|N[j])-2 for j in N[i]]) for i in range(c)]
        r = [v if v>=2 else 0 for v in r]
        P = K//(R-1)-(R-2)
        if P<0:
            continue
        def visit(j,p,b,ns):
            if j<len(S):
                v = min(p if 0 in S[j] else b,b//cost[j] if cost[j] else p)
                for w in range(v+1):
                    yield from visit(j+1,p-w*(0 in S[j]),b-w*cost[j],ns+[w])
            else:
                yield ns
        for ns in visit(0,P,K,[]):
            stage[R,"boxes"] += 1
            q = [[j for j,M in enumerate(S) if i not in M] for i in range(c)]
            if any(sum(ns[j] for j in free)<len(N[i]) for i,free in enumerate(q)):
                continue
            if any(ns[j] and L[j]>=sum(ns) for j in range(len(S))):
                continue
            stage[R,"degrees"] += 1
            for i,free in enumerate(q):
                # Full rows are allowed here: their degree offset is -2.
                # Count required P-Q incidences and both ends of a
                # forced clique INSIDE Q. These incidences are disjoint.
                charge = sum(ns[j]*v.get(i,0) for j,v in enumerate(req))
                charge += r[i]*max(0,r[i]-1)
                charge += sum(ns[j]*(2-2*len(S[j])) for j in free)
                charge += sum(ns[j]*cost[j] for j in range(len(S)) if j not in free)
                if charge>K:
                    break
            else:
                stage[R,"charge_ok"] += 1
                residual.append(((A,B,H,e),[(sorted(M),z) for M,z in zip(S,ns) if z]))
    print("R : shapes, multiplicity vectors, degree-feasible vectors, charge-feasible vectors")
    for R in range(2,7):
        print(R,*(stage[R,k] for k in ("shapes","boxes","degrees","charge_ok")))
    print("surviving shapes/counts", Counter(z for z,_ in residual))
    print("first residual profiles",residual[:10])
audit()
```
