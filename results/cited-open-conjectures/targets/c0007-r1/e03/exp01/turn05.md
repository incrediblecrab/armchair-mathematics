```python
from itertools import combinations as C
from collections import Counter
from threading import Timer
from time import monotonic
from hashlib import sha256
import gzip, tempfile
from pathlib import Path
from pysat.card import CardEnc, EncType
from pysat.solvers import Glucose4, Minisat22

# Case 19 has an exact cut P|H|25: all 18 prefix vertices are red
# to 25, all six suffix vertices blue (minimum blue degree >= 6).
# First exhaust the 2^15 ordered suffixes using a relaxation which
# does not guess any edge of P. Keep its non-exclusions separate from
# the subsequently tested full interior CNFs.
P = tuple(range(1,19))
H = tuple(range(19,25))
Z = 25
hp = tuple(C(H,2))
full = 63
def cap(n):
    return sum(max(n-i,0) for i in range(1,5))
def subsets(k):
    return [sum(1<<i for i in s) for s in C(range(6),k)]

# An edge which belongs to no AP6 of K25 can simultaneously be blue.
# This is an existence-preserving saturation, not a condition on every
# avoiding colouring. Recanonicalizing the endpoints preserves it.
ap_edges = set()
for x,b,c,d,e,f in C(range(1,26),6):
    ap_edges.update(((x,f),(b,f),(b,e),(c,e),(c,d)))
safe = set(C(range(1,26),2))-ap_edges
print("unconditionally safe blue edges",sorted(safe),flush=True)

# For each possible mask of a prefix row into H, append one abstract
# earlier vertex x before H and 25. Count actual AP6s on these eight
# vertices. The mask is impossible if any occurs. Additionally, two
# such rows x<b cannot both use f when b uses e<f and there are
# c<d<e in H with ce,cd blue. In particular every column f can be
# used in such a mask by at most one row in the entire prefix.
import numpy as np
from scipy.optimize import linprog
S = tuple(range(6))
six = tuple(C(range(8),6))
Q = np.arange(64,dtype=np.int64)
pop = np.array([m.bit_count() for m in range(64)],dtype=np.int64)
marg = np.array([((Q>>i)&1) for i in S],dtype=np.int64)
l3 = [n*(n-1)//2-min(n*n//4,5*n//2,(7*n-25)//2 if n>10 else 1000)
      for n in range(13)]

def projection(mask):
    A=[0]*8
    for i,(u,v) in enumerate(hp):
        if mask>>i&1:
            j,k=u-18,v-18
            A[j]|=1<<k
            A[k]|=1<<j
    for j in range(1,7):
        A[7]|=1<<j
        A[j]|=1<<7
    if any(not (mask>>i&1) and p in safe for i,p in enumerate(hp)):
        return "saturation",None
    def blue(i,j):
        return A[i]>>j&1
    if any(blue(x,f) and blue(b,f) and blue(b,e) and blue(c,e) and blue(c,d)
           for x,b,c,d,e,f in C(range(1,8),6)):
        return "suffix AP6",None
    # AP4 starts in P number >=58-(17+16+14)=11, from peeling.
    # A red triple in H has >=11-3 common red neighbours in P,
    # whereas the common red neighbours of a red triple form a blue clique.
    if any(not any(blue(i,j) for i,j in C(t,2)) for t in C(range(1,7),3)):
        return "red triple versus prefix starts",None
    if any(all(blue(i,j) for i,j in C(t,2)) for t in C(range(1,7),5)):
        return "blue K6 with 25",None

    forbidden=0
    for _,b,c,d,e,f in (s for s in six if s[0]==0):
        if blue(b,f) and blue(b,e) and blue(c,e) and blue(c,d) and f!=7:
            forbidden |= 1<<(f-1)
    good=np.flatnonzero((Q&forbidden)==0)
    if any(not any((m>>i)&1 for m in good) and A[i+1].bit_count()<6 for i in S):
        return "suffix degree",None

    # Count 11 designated AP4-start rows separately; other starts
    # may remain undesignated. There is at most one blue from the
    # designated rows in each column. The variables are counts of
    # masks in each of the two groups.
    g=len(good)
    E=np.zeros((2,2*g),dtype=np.int64)
    E[0,:g]=1; E[1,g:]=1
    rhs=np.array([11,7],dtype=np.int64)
    rows=[]; bounds=[]
    def add(x,b,group=False):
        x=np.asarray(x,dtype=np.int64)
        rows.append(np.r_[x,0*x if group else x])
        bounds.append(b)
    for i in S:
        add(marg[i,good],1,True)
        add(-marg[i,good],A[i+1].bit_count()-6)
        useful=sum(1<<e for e in range(i)
                   if any(blue(c+1,e+1) and blue(c+1,d+1)
                          for c,d in C(range(e),2)))
        if useful:
            add(marg[i,good]*((good&useful)!=0),1)
    for i,j in C(S,2):
        if not blue(i+1,j+1):
            # For a red pair of suffix vertices, its common red
            # neighbourhood avoids a red triangle, so has size <=12.
            hh=sum(k not in (i,j) and not blue(i+1,k+1) and
                   not blue(j+1,k+1) for k in S)
            add((good&((1<<i)|(1<<j)))==0,12-hh)
    budget=90-58-6-mask.bit_count()
    add(pop[good],budget)
    A0=np.array(rows,dtype=np.int64)
    b0=np.array(bounds,dtype=np.int64)
    # Exact feasibility rejection via a rational dual of the slack
    # LP. The LP solver only proposes multipliers. Pay explicitly for
    # all rounding residuals using 0<=count<=18 and slack<=100.
    A1=np.column_stack([A0,-np.ones(len(rows),dtype=np.int64)])
    E1=np.column_stack([E,[0,0]])
    cost=np.zeros(2*g+1,dtype=np.int64); cost[-1]=1
    r=linprog(cost,A_ub=A1,b_ub=b0,A_eq=E1,b_eq=rhs,method="highs")
    assert r.success
    if r.fun>1e-7:
        scale=100000
        y=np.minimum(0,np.rint(scale*r.ineqlin.marginals).astype(np.int64))
        z=np.rint(scale*r.eqlin.marginals).astype(np.int64)
        residual=cost*scale-y@A1-z@E1
        cert=int(y@b0+z@rhs+np.minimum(residual,0)@np.r_[[18]*(2*g),100])
        assert cert>0
        return "checked infeasible cross counts",None
    return "survives",(mask,forbidden,budget)

stats=Counter()
live=[]
for m in range(1<<15):
    why,data=projection(m)
    stats[why]+=1
    if data is not None:
        live.append(data)
print("a=19 suffix partition:",dict(stats),"total",sum(stats.values()),flush=True)
print("surviving (suffix blue edges,forced zero columns,cross budget):",
      dict(Counter((m.bit_count(),f.bit_count(),b) for m,f,b in live)),flush=True)
print("surviving mask digest",sha256(",".join(str(m) for m,_,_ in live).encode()).hexdigest(),
      "first 12",live[:12],flush=True)

# A second exact projection: incorporate all ordered AP6 constraints
# with at least three vertices in H|25, and the exact positions of 11
# distinct AP4 starts in P. Obtain checked UNSAT proofs where possible.
# Proof CNFs are relaxations, so even a SAT answer is NOT a witness.
out=Path(tempfile.mkdtemp(prefix="ap6-suffix-proof-"))
def instance(m,f,budget):
    cl=[]; n=18*6+18
    B=lambda p,i:6*p+i+1
    T=lambda p:109+p
    def at(lits,k):
        nonlocal n
        if k<0: cl.append([]); return
        if k>=len(lits): return
        obj=CardEnc.atmost(lits,bound=k,top_id=n,encoding=EncType.seqcounter)
        n=obj.nv; cl.extend(obj.clauses)
    adj={(u,v) for i,(u,v) in enumerate(hp) if m>>i&1}
    adj.update((v,25) for v in H)
    for i in S:
        col=[B(p,i) for p in range(18)]
        at([-x for x in col],18-max(0,6-sum(H[i] in e for e in adj)))
        for p in range(18):
            if f>>i&1: cl.append([-col[p]])
            for q in range(p):
                cl.append([-T(p),-col[p],-col[q]])
    # No vertex among the last three of P can start AP4 in P.
    cl.extend([[-T(p)] for p in (15,16,17)])
    at([-T(p) for p in range(15)],4)
    at([B(p,i) for p in range(18) for i in S],budget)
    for i,j in C(S,2):
        if (H[i],H[j]) in adj: continue
        hh=sum(k!=i and k!=j and tuple(sorted((H[k],H[i]))) not in adj and
               tuple(sorted((H[k],H[j]))) not in adj for k in S)
        common=[]
        for p in range(18):
            n+=1
            cl.append([B(p,i),B(p,j),n])
            common.append(n)
        at(common,12-hh)
    for t in (1,2,3):
        for right in C((*H,25),6-t):
            for left in C(range(1,19),t):
                x,b,c,d,e,g=left+right
                es=((x,g),(b,g),(b,e),(c,e),(c,d))
                if any(v<19 or (u>=19 and (u,v) not in adj) or
                       (u<19 and v==25) for u,v in es):
                    continue
                cl.append([-B(u-1,v-19) for u,v in es if u<19])
    return cl

def rup(cl,proof):
    with Minisat22() as s:
        dead=False
        for c in cl:
            if not s.add_clause(c,no_return=False):
                dead=True; break
        for line in proof:
            w=line.split()
            if not w or w[0]=="d": continue
            assert w[-1]=="0"
            c=list(map(int,w[:-1]))
            if not dead and s.propagate(assumptions=[-v for v in c])[0]:
                return False
            if not c: return True
            if not dead: dead=not s.add_clause(c,no_return=False)
    return False

start=monotonic()
ans=Counter()
for m,f,b in sorted(live,key=lambda t:(t[2],-t[1].bit_count(),t[0])):
    if monotonic()-start>110 or sum(ans.values())>=120: break
    cl=instance(m,f,b)
    with Glucose4(bootstrap_with=cl,with_proof=True) as g:
        ti=Timer(1.0,g.interrupt); ti.start()
        try: val=g.solve_limited(expect_interrupt=True)
        finally: ti.cancel(); ti.join()
        if val is False:
            pr=g.get_proof()
            assert rup(cl,pr)
            data=("\n".join(pr)+"\n").encode()
            with gzip.open(out/(str(m)+".rup.gz"),"wb") as w: w.write(data)
            if ans["checked UNSAT"]<3:
                print("checked suffix proof",m,len(pr),sha256(data).hexdigest(),flush=True)
            ans["checked UNSAT"]+=1
        else:
            ans["relaxation SAT" if val else "unknown"]+=1
print("ordered cross-profile results",dict(ans),"proof directory",out,flush=True)
```
