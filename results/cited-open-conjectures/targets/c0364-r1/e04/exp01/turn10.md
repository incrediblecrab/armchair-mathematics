```python
from itertools import combinations, combinations_with_replacement, permutations
from collections import defaultdict, Counter
from fractions import Fraction
from math import lcm
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType
from scipy.optimize import linprog
import numpy as np
import time

# Separate the finite slack-pattern search (SAT) from exact certificates
# for a pattern's impossibility. No bound is placed on any hive height.
start=time.monotonic()
V=[(i,j) for i in range(8) for j in range(8-i)]
ix={z:k for k,z in enumerate(V)}
inn=[k for k,(i,j) in enumerate(V) if i*j and i+j<7]
adj=[{ix[i+a,j+b] for a,b in ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
      if (i+a,j+b) in ix} for i,j in V]
rows=[]
for i in range(36):
    for j in sorted(adj[i]):
        p=adj[i]&adj[j]
        if i<j and len(p)==2:
            r=np.zeros(36,dtype=np.int32); r[[i,j]]=1; r[list(p)]=-1
            rows.append(r)
R=np.array(rows); N=R[:,inn]
assert N.shape==(63,15)
idx={tuple(r):i for i,r in enumerate(R)}
sym=[]
for perm in permutations(range(3)):
    vperm=[ix[tuple((i,j,7-i-j)[a] for a in perm[:2])] for i,j in V]
    sym.append(np.array([idx[tuple(r[vperm])] for r in R]))

flats={()}
for u in N:
    if np.any(np.all(N==-u,axis=1)):
        flats.add(tuple(np.flatnonzero(np.all(N==u,axis=1)|np.all(N==-u,axis=1))))
seen=set()
for i,j in combinations(range(63),2):
    u,v=N[[i,j]]
    det=np.outer(u,v)-np.outer(v,u)
    nz=np.argwhere(det)
    if not len(nz): continue
    a,b=nz[0]
    c=N[:,a]*v[b]-N[:,b]*v[a]; e=u[a]*N[:,b]-u[b]*N[:,a]
    J=tuple(np.flatnonzero(np.all(det[a,b]*N==c[:,None]*u+e[:,None]*v,axis=1)))
    if J in seen: continue
    seen.add(J)
    Q=N[list(J)][:,[a,b]]
    cross=np.outer(Q[:,0],Q[:,1])-np.outer(Q[:,1],Q[:,0])
    if np.all(cross.min(axis=1)<0) and np.all(cross.max(axis=1)>0): flats.add(J)
def canon(J): return min(tuple(sorted(int(o[x]) for x in J)) for o in sym)
modes=[]
for J in sorted({canon(j) for j in flats},key=lambda j:(-len(j),j)):
    if not any(set(J)<=set(o[list(K)]) for K in modes for o in sym): modes.append(J)
print("d>=13 maximal flat modes:",len(modes),flush=True)

# g(j,k) means slack j >= k. Each signed unit-subset displacement
# has deficits at most 2; retain level 3 for multiples and equalities.
def g(j,k): return 1+int(j)*3+int(k)-1
modevars=[190+i for i in range(len(modes))]
S=Solver(name="g4")
def clause(c): S.add_clause([int(x) for x in c])
for j in range(63):
    for k in (1,2): clause([-g(j,k+1),g(j,k)])
for m,mm in combinations(modevars,2): clause([-m,-mm])
def key(d): return [g(j,d[j]) for j in np.flatnonzero(d)]
B=((np.arange(1,1<<15)[:,None]>>np.arange(15))&1).astype(np.int16)
T=B@N.astype(np.int16).T
top=modevars[-1]
neg=[]
for t in T:
    clause([-v for v in key(np.maximum(-t,0))])
    top+=1; neg.append(top)
    clause([top]+[-v for v in key(np.maximum(t,0))])
for j in range(15):
    for m in (2,3):
        t=m*N[:,j]
        clause([-v for v in key(np.maximum(-t,0))])
        top+=1; neg.append(top)
        clause([top]+[-v for v in key(np.maximum(t,0))])
enc=CardEnc.atmost(neg,2,top_id=top,encoding=EncType.seqcounter)
S.append_formula(enc.clauses)
# Exact linear equalities among pairs of rhombus slacks. Propagate
# lower bounds on either sum to the opposite sum, including capped bins.
pairs=defaultdict(list)
for i,j in combinations(range(63),2): pairs[tuple(R[i]+R[j])].append((i,j))
rels=0
for group in pairs.values():
    for A,Bb in permutations(group,2):
        rels+=1
        for t in range(4):
            for u in range(4):
                antecedent=([-g(A[0],t)] if t else [])+([-g(A[1],u)] if u else [])
                for k in range(1,4):
                    l=t+u-k+1
                    if 1<=l<=3: clause(antecedent+[g(Bb[0],k),g(Bb[1],l)])
print("SAT variables",S.nof_vars(),"clauses",S.nof_clauses(),
      "oriented pair-sum identities",rels,flush=True)

# A positive dependence sum c_i N_i=0 on zero rhombi forces all
# participating normals to vanish on the whole fiber. Record it for
# every mode, even when discovered while testing a different mode.
learned=set()
def circuit(J):
    J=tuple(sorted(set(map(int,J))))
    if J in learned: return
    learned.add(J)
    clause([g(i,1) for i in J]+[m for m,K in zip(modevars,modes) if set(J)<=set(K)])
npairs=defaultdict(list)
for i,j in combinations_with_replacement(range(63),2):
    npairs[tuple(N[i]+N[j])].append((i,j))
for i,r in enumerate(N):
    for j in np.flatnonzero(np.all(N==-r,axis=1)): circuit((i,j))
    for p in npairs.get(tuple(-r),[]): circuit((i,)+p)
for z,ps in npairs.items():
    for p in ps:
        for q in npairs.get(tuple(-u for u in z),[]): circuit(p+q)

def positive_cert(A,b):
    # Floating LP only selects a support. The returned integer relation
    # A^T y=0, b.y>0 is independently checked with exact arithmetic.
    E=np.vstack((A.T,b))
    rhs=np.r_[np.zeros(A.shape[1]),1]
    res=linprog(np.ones(len(A)),A_eq=E,b_eq=rhs,bounds=(0,None),method="highs")
    if not res.success: return None
    ids=np.flatnonzero(res.x>1e-8)
    fs=[Fraction(float(res.x[i])).limit_denominator(10**6) for i in ids]
    den=lcm(*(q.denominator for q in fs))
    v=np.array([q.numerator*(den//q.denominator) for q in fs],dtype=object)
    assert min(v)>0 and np.all(v@A[ids]==0) and v@b[ids]>0
    return ids

hist=Counter()
resolved=[]; unresolved=[]
for mi,(m,J) in enumerate(zip(modevars,modes)):
    begun=time.monotonic()
    if begun-start>245: break
    while time.monotonic()-begun<20 and time.monotonic()-start<250:
        S.conf_budget(180000)
        ok=S.solve_limited(assumptions=[m])
        if ok is False:
            resolved.append(mi)
            print("mode",mi,"UNSAT","forced flat",J,"seconds",round(time.monotonic()-begun,2),flush=True)
            break
        if ok is None:
            unresolved.append((mi,"SAT conflict budget")); break
        model=S.get_model()
        L=np.array([sum(model[g(j,k)-1]>0 for k in range(1,4)) for j in range(63)])
        Z=np.flatnonzero(L==0)
        out=np.array([int(i not in J) for i in Z])
        ids=positive_cert(N[Z],out) if out.any() else None
        if ids is not None:
            for o in sym: circuit(o[Z[ids]])
            hist["forced-flat exclusions"]+=1
            continue
        ub=np.flatnonzero(L<3)
        A=np.vstack([R,-R[ub]])
        b=np.r_[L,-L[ub]]
        ids=positive_cert(A,b)
        if ids is not None:
            for o in sym:
                cut=[]
                for i in ids:
                    if i<63:
                        if L[i]: cut.append(-g(o[i],L[i]))
                    else:
                        j=ub[i-63]; cut.append(g(o[j],L[j]+1))
                clause(cut)
            hist["exact Farkas exclusions"]+=1
            continue
        # A feasible real pattern is not automatically an integer counterexample.
        # Save its exact combinatorial specification for the next refinement.
        unresolved.append((mi,"real pattern remaining"))
        if hist["real patterns"]==0:
            print("first unresolved slack bins in row order:",L.tolist(),"mode",mi,flush=True)
        hist["real patterns"]+=1
        break
    else:
        unresolved.append((mi,"wall budget"))
    if mi%4==3:
        print("processed",mi+1,"resolved",len(resolved),"refinements",dict(hist),
              "wall",round(time.monotonic()-start,1),flush=True)
print("completed mode indices",resolved,"other tested modes",unresolved,
      "untested",len(modes)-len(resolved)-len(unresolved))
print("total exact positive dependencies installed",len(learned),"refinements",dict(hist),
      "seconds",round(time.monotonic()-start,1),flush=True)
```
