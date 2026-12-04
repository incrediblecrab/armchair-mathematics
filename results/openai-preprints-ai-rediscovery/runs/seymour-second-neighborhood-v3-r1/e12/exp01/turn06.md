```python
from itertools import combinations
from functools import reduce
from fractions import Fraction
from math import lcm
import random, time
import numpy as np
import networkx as nx
from threadpoolctl import threadpool_limits

# Look for a boundary on which no single forced row vetoes every
# profitable J-disjoint set. Keep the actual integral Hall flow as well.
rng = random.Random(608967)
end = time.monotonic() + 238
count = [0, 0, 0]
best = (-1, None)

def analyze(F, R, v, z, m):
    global best
    n = len(F)
    U = set(range(n))
    D = {i for i in U if z[i] == 0}
    H = U - D - {v}
    if not D or v in D or len(H) < 3:
        return
    wt = lambda S: sum(z[i] for i in S)
    old = [2*wt(F[i])-wt(R[i]) for i in range(n)]
    if not all(old[i] == m for i in U-{v}) or old[v] >= 0:
        return
    count[1] += 1
    T = {i: (F[i] | set().union(*(F[k] for k in F[i]&H))) & H for i in H}
    b = {i:2*wt(F[i]&H)-wt(T[i]) for i in H}
    t = z[v]
    seed = {i for i in H if b[i] <= 0}
    J = set(seed)
    while True:
        new = {i for i in H-J if b[i] <= t and F[i]&J}
        if not new: break
        J |= new
    assert all(v in F[i] and b[i]+t==m+wt((R[i]&H)-T[i]) for i in J)
    if len(J)<2: return
    E = {j for j in H-J if all(j in T[i] for i in J)}
    Eold = {j for j in H-J if all(j in R[i] for i in J)}
    def hall(S):
        N = nx.DiGraph()
        N.add_nodes_from(['s','t'])
        dem = 2*wt(S)
        for i in sorted(S):
            N.add_edge('s',('l',i),capacity=2*z[i])
            for j in {i}|(F[i]&H):
                N.add_edge(('l',i),('r',j),capacity=dem+1)
        for j in sorted(H):
            N.add_edge(('r',j),'t',capacity=z[j])
        cut,(L,_) = nx.minimum_cut(N,'s','t')
        if cut < dem:
            O = {i for i in S if ('l',i) in L}
            cover = O | (set().union(*(F[k] for k in O)) & H)
            assert 2*wt(O)-wt(cover) == dem-cut > 0
            return O,None
        val,f = nx.maximum_flow(N,'s','t')
        assert val == dem
        return None,[(i,j,f[('l',i)][('r',j)]) for i in sorted(S)
                     for j in sorted({i}|(F[i]&H)) if f[('l',i)][('r',j)]]
    # Enumerate sets by Gray code only on modest exteriors.
    if len(H-J)>14: return
    opt = sorted(H-J)
    accepted = set()
    examples = []
    pos = 0
    for size in range(1,len(opt)+1):
        for tup in combinations(opt,size):
            O = set(tup)
            C = O | (set().union(*(F[k] for k in O)) & H)
            p = 2*wt(O)-wt(C)
            if p<=0: continue
            pos+=1
            allow = {i for i in J if wt(O-T[i]) < b[i]+t}
            assert allow!=J, ('strict repair', F,v,z,O)
            if allow-accepted or not examples:
                examples.append((tup,p,sorted(J-allow)))
            accepted |= allow
    if not pos: return
    count[2]+=1
    score = 10000*int(accepted==J) + 10*len(accepted) + min(5,len(Eold)) + int(bool(E))
    if score > best[0]:
        fail,flow = hall(Eold)
        assert not fail
        best=(score,dict(F=[sorted(a) for a in F],v=v,D=sorted(D),z=z,m=m,
              root_gap=old[v],b=b,seed=sorted(seed),J=sorted(J),E=sorted(E),
              Eold=sorted(Eold),hall_on_Eold=flow,profitable_disjoint_count=pos,
              sample_owner_profit_veto=examples,universal_veto_rows=sorted(J-accepted)))
    return accepted==J

def inspect(F,roots):
    n=len(F)
    R = [s|set().union(*(F[k] for k in s)) for s in F]
    M=np.array([[2*int(j in F[i])-int(j in R[i]) for j in range(n)] for i in range(n)])
    count[0]+=1
    for v in roots:
        # All positive-support boundary endpoints, whenever the nonroot
        # row equations have rank n-1 and the kernel has nonzero sum.
        A=M.copy()
        A[v]=1
        rhs=np.ones((n,2))
        rhs[v,0]=0
        rhs[:,1]=0
        rhs[v,1]=1
        try: s=np.linalg.solve(A,rhs)
        except np.linalg.LinAlgError: continue
        if not np.all(np.isfinite(s)) or np.max(np.abs(s))>1e6: continue
        a,c=s.T
        lo,hi=-np.inf,np.inf
        feasible=True
        for ai,ci in zip(a,c):
            if ci>1e-8: lo=max(lo,-ai/ci)
            elif ci< -1e-8: hi=min(hi,-ai/ci)
            elif ai < -1e-7: feasible=False; break
        if not feasible or lo>hi+1e-7: continue
        for val in {lo,hi}:
            if not np.isfinite(val) or abs(val)>1e6: continue
            y=a+val*c
            if y[v]<1e-7 or M[v]@y >= -1e-7: continue
            fr=[Fraction(float(x)).limit_denominator(10000) for x in y]
            m=reduce(lcm,(x.denominator for x in fr),1)
            z=[int(x*m) for x in fr]
            if min(z)<0: continue
            if analyze(F,R,v,z,m): return True
    return False

def run():
    # Tight circulants, then directed paths returning to a common root;
    # then perturb these templates, keeping orientation.
    for n in range(5,27):
        for k in range(1,(n-1)//2+1):
            F=[{(i+j)%n for j in range(1,k+1)} for i in range(n)]
            if inspect(F,[0]): return
    it=0
    while time.monotonic()<end:
        it+=1
        n=rng.randrange(6,15)
        if it%3==0:
            s={0}
            F=[set() for _ in range(n)]
            start=1
            while start<n:
                length=rng.randint(2,min(5,n-start)) if n-start>=2 else 1
                if n-start-length==1: length+=1
                F[0].add(start)
                for i in range(start,start+length-1): F[i].add(i+1)
                F[start+length-1].add(0)
                start+=length
        else:
            k=rng.randrange(1,(n-1)//2+1)
            F=[{(i+j)%n for j in range(1,k+1)} for i in range(n)]
        for _ in range(rng.randint(1,n+1)):
            i,j=rng.sample(range(n),2)
            F[i].discard(j); F[j].discard(i)
            if rng.randrange(3): F[i].add(j)
        if inspect(F,[0]+rng.sample(range(1,n),min(3,n-1))): return

with threadpool_limits(limits=1):
    run()
print("graphs, exact negative-root boundaries, boundaries with multiple forced rows and disjoint profits:",count)
print("best exact certificate:",best[1])
```
