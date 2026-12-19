```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import Counter
from math import comb
import networkx as nx
from pysat.solvers import Solver
from pysat.card import CardEnc
from pysat.formula import IDPool

# Reconstruct the degree-18 profile reduction without assuming the
# previously reported bound on the number of edges in its 18-side.
def f(n):
    return comb(n-4,2) if n>=6 else 0

def triangle_max(n):
    V=range(n)
    P=list(combinations(V,2))
    edge={q:j+1 for j,q in enumerate(P)}
    base=[[-edge[a,b],-edge[a,c],-edge[b,c]] for a,b,c in combinations(V,3)]
    base.extend([edge[a,z],edge[b,z],edge[b,e],edge[c,e],edge[c,d]]
                for a,b,c,d,e,z in combinations(V,6))
    for k in range(n*5//2, f(n)-1, -1):
        pool=IDPool(start_from=len(P)+1)
        cnf=base+CardEnc.atleast(list(edge.values()),bound=k,vpool=pool).clauses
        for v in V:
            cnf+=CardEnc.atmost([edge[q] for q in P if v in q],bound=5,vpool=pool).clauses
        with Solver(name="g4",bootstrap_with=cnf,with_proof=True) as s:
            if s.solve():
                pos=set(s.get_model())
                M=sum(1<<j for j,q in enumerate(P) if edge[q] in pos)
                assert M.bit_count()==k
                print("triangle-free ordered side",n,"maximum",k,"witness",hex(M),flush=True)
                return k
            proof=s.get_proof()
        with Solver(name="m22",bootstrap_with=cnf) as ck:
            additions=0
            for line in proof:
                if line.startswith("d"): continue
                q=list(map(int,line.split()))
                assert q.pop()==0 and not ck.propagate(assumptions=[-u for u in q])[0]
                ck.add_clause(q); additions+=1
            assert not ck.propagate()[0]
        print("triangle-free side",n,"edges >=",k,"RUP-UNSAT",additions,flush=True)

c11=triangle_max(11)
# All five exhaustive 12-side classes from turn 1.
c12=max(x.bit_count() for x in (0x55295ebbc1a0570,0x55295ebbc1e0570,
              0x55295ebbc1e0470,0x24c607cfae1c01f0,0x5aa8aaafc156780))
atlas=nx.graph_atlas_g()

def profiles(n,d,k,sidecap,target):
    # Pivot of maximum red degree d; W=N_red(p), H=the other t vertices.
    # x[i] = number of blue edges from i in H to W. Since d is a
    # maximum, x[i] >= deg_H(i). Enumerate the vector, not just its sum.
    t=n-1-d
    V=tuple(range(t))
    Q=list(combinations(V,2))
    subs=[tuple(i for i in V if s>>i&1) for s in range(1<<t)]
    result=[]
    for H in atlas:
        if len(H)!=t: continue
        E=set(tuple(sorted(q)) for q in H.edges)
        clique=lambda S: all(q in E for q in combinations(S,2))
        if any(clique(S) for S in combinations(V,k)): continue
        if any(not any(q in E for q in combinations(S,2)) for S in combinations(V,5)): continue
        z=len(E)
        m=sum(1<<j for j,q in enumerate(Q) if q in E)
        deg=tuple(sum(i in q for q in E) for i in V)
        aut=[tuple(p[i] for i in V) for p in nx.isomorphism.GraphMatcher(H,H).isomorphisms_iter()]
        counts=[sum(q in E for q in combinations(S,2)) for S in subs]
        cs=[]
        for S in subs:
            if 2<=len(S)<k and clique(S):
                # A red q-clique has a common red neighbourhood avoiding
                # K_(k-q), AP6, of size <=0,5,12 for k-q=1,2,3.
                cs.append((S,d-{1:0,2:5,3:12}[k-len(S)]))
        slack=d+sidecap+t*d-z-target
        if slack<0: continue
        for h in range(slack+1):
            for inc in combinations_with_replacement(V,h):
                x=list(deg)
                for i in inc: x[i]+=1
                x=tuple(x)
                if max(x)>d or any(tuple(x[i] for i in p)<x for p in aut): continue
                if any(sum(x[i] for i in S)<lb for S,lb in cs): continue
                for w in range(max(f(d),target-d-z-t*d+sum(x)),sidecap+1):
                    edges=d+w+z+t*d-sum(x)
                    passes=True
                    for S,ez in zip(subs,counts):
                        b=w+len(S)*d-sum(x[i] for i in S)+ez
                        if b<f(d+len(S)) or b+d<f(d+1+len(S)):
                            passes=False; break
                    result.append((edges,passes,w,m,x))
    return result

p18=[]
for d,cap in ((11,c11),(12,c12)):
    L=profiles(18,d,4,cap,94)
    p18+=L
    print("18 vertices, pivot",d,"profile counts before/after subset density",
          sorted(Counter(e for e,b,*_ in L).items()),
          sorted(Counter(e for e,b,*_ in L if b).items()),flush=True)
max18=max(e for e,b,*_ in p18 if b)
assert max18>=94
print("18-side edge upper bound",max18,flush=True)

L=profiles(25,18,5,max18,213)
print("degree-18 25-vertex counts before/after subset density",
      sorted(Counter(e for e,b,*_ in L).items()),
      sorted(Counter(e for e,b,*_ in L if b).items()),flush=True)

# Extra necessary constraints: for every red clique Q in H, W minus
# the union of its blue-to-Q sets is triangle-free, blue complete, or
# empty respectively. Check the exact incidence-pattern relaxation by
# splitting W into 18 rows. Further bound e(W) by the constraints on
# any induced subset of W whose size is known.
for e,b,w,m,x in L:
    if b:
        print("surviving profile",e,"W edges",w,"H red-mask",hex(m),
              "blue-to-W counts",x,flush=True)
```
