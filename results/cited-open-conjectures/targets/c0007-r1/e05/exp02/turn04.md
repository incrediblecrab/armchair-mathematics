```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools as I, math, collections, time
import numpy as np
from scipy.sparse import coo_matrix
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Try to build a primal certificate, without separating further weak cuts.
# A 13-vertex local K3/AP6 law can be joined in red to the actual 12-block.
# Only use 13-hosts in which EVERY blue AP6 is a blue K6. On deleting their
# blue K6 six-masks only the all-blue four-root needs a new population law.
# Normalize later. All calculations up to the LP are integer counts.
n=13
pairs=list(I.combinations(range(n),2))
E={p:h+1 for h,p in enumerate(pairs)}
def eid(a,b):return E[tuple(sorted((a,b)))]
S6=list(I.combinations(range(n),6))
paths=[tuple(eid(s[i],s[j]) for i,j in ((0,5),(1,5),(1,4),(2,4),(2,3))) for s in S6]
six=[tuple(E[p] for p in I.combinations(s,2)) for s in S6]
base=[[E[p] for p in I.combinations(s,2)] for s in I.combinations(range(n),3)]
for P,J in zip(paths,six):
    base.extend([[-h for h in P]+[j] for j in J if j not in P])
B=len(pairs)
# Gaps that two common blue neighbours of a blue K4 can jointly occupy:
# their mutual edge must be red and must be an edge of the AP traversal.
good={(0,4),(1,4),(1,3),(2,3),(2,2)}
common=lambda x:x%16==15
def legal(x,y):
    return not(common(x) and common(y)) or tuple(sorted((x//16,y//16))) in good

def masks():
    out=set()
    # Deterministic clique examples; include both orientations.
    for a in range(1,13):
        out.add(sum(1<<h for h,(i,j) in enumerate(pairs) if (i<a)==(j<a)))
    rng=np.random.default_rng(413)
    for cap,steps in [(1,100),(3,150),(8,160)]:
        k6=list(range(B+1,B+len(S6)+1))
        cl=base+[[-v for v in P]+[k] for P,k in zip(paths,k6)]
        card=CardEnc.atmost(k6,cap,top_id=k6[-1],encoding=EncType.seqcounter)
        edge=CardEnc.atmost(list(range(1,B+1)),52,top_id=card.nv,encoding=EncType.seqcounter)
        beg=time.monotonic(); solved=0
        with Solver(name="cadical195",bootstrap_with=cl+card.clauses+edge.clauses) as so:
            for h in range(steps):
                if time.monotonic()-beg>24:break
                if h%6==0:
                    so.set_phases([int(v)*int(rng.choice([-1,1])) for v in range(1,B+1)])
                ass=[int(v)*int(rng.choice([-1,1])) for v in rng.choice(np.arange(1,B+1),size=h%4,replace=False)]
                so.conf_budget(1800)
                hit=so.solve_limited(assumptions=ass)
                if hit is False and not ass:break
                if hit is not True:continue
                model=set(so.get_model())
                m=sum(1<<h for h in range(B) if h+1 in model)
                out.add(m);solved+=1
                so.add_clause([-(h+1) if m>>h&1 else h+1 for h in range(B)])
        print("SAT K6 cap",cap,"models",solved,flush=True)
    return sorted(out)

s4=list(I.combinations(range(n),4))
def em(ids):return sum(1<<(j-1) for j in ids)
test4=[em([E[p] for p in I.combinations(s,2)]) for s in s4]
test6=[em(J) for J in six];testp=[em(P) for P in paths]
test3=[em([E[p] for p in I.combinations(s,2)]) for s in I.combinations(range(n),3)]
flagdata=[[(16*sum(i<v for i in s),[eid(i,v)-1 for i in s]) for v in range(n) if v not in s] for s in s4]
def pc(x):
    return collections.Counter((a,b) if a<=b else (b,a) for a,b in I.combinations(x,2))
K=pc([]); groups=[]
for s in I.combinations(range(6),4):
    a,b=[16*sum(i<x for i in s)+15 for x in range(6) if x not in s]
    K[a,b]+=1
GS=[]; actual=collections.Counter()
for m in masks():
    t=sum(m&J==J for J in test6)
    assert t==sum(m&P==P for P in testp) and all(m&J for J in test3)
    H=collections.Counter()
    for J,info in zip(test4,flagdata):
        if m&J!=J:continue
        X=tuple(sorted(g+sum(((m>>h)&1)<<i for i,h in enumerate(es)) for g,es in info))
        H.update(pc(X));actual[X]+=1
    H.subtract({k:t*v for k,v in K.items()})
    assert min(H.values())>=0
    H=+H
    assert all(legal(a,b) for a,b in H)
    GS.append((m,t,H))
print("hosts",len(GS),"by deleted six-sets",sorted(collections.Counter(g[1] for g in GS).items()),
      "distinct original all-blue profiles",len(actual),flush=True)

def attempt(level,limit):
    def proj(i):
        if level==0:return i//16+1 if common(i) else 0
        if level==1:return i//16+5*int(common(i))
        if level==2:return 0 if i%16==0 else i
        return i
    def pp(x,y):return tuple(sorted((proj(x),proj(y))))
    HH=[]
    for _,_,H in GS:
        T=collections.Counter()
        for (x,y),v in H.items():T[pp(x,y)]+=v
        HH.append(T)
    keys=sorted(set.union(*(set(T) for T in HH)))
    idx={k:i+1 for i,k in enumerate(keys)}
    profiles=set()
    def emit(X):
        X=tuple(sorted(X))
        if X not in profiles and all(k in idx for k in I.combinations(X,2)):
            profiles.add(X)
    labels=sorted(set(I.chain.from_iterable(keys)))
    if level<2:
        # Enumerate ALL populations: try one token at a time, pruning any
        # prefix which already has a zero-mass pair.
        def rec(X,ys):
            if len(X)==9:emit(X);return
            for j,a in enumerate(ys):
                rec(X+(a,),[b for b in ys[j:] if (a,b) in idx])
        rec((),labels)
    else:
        rng=np.random.default_rng(1404)
        src=sorted({tuple(sorted(map(proj,X))) for X in actual})
        for X in src:emit(X)
        for rep in range(14):
            if len(profiles)>limit:break
            for X in src:
                # Start with a maximal compatible subset of an observed root.
                Z=[]
                for j in rng.permutation(9):
                    a=X[j]
                    if all(tuple(sorted((a,b))) in idx for b in Z):Z.append(a)
                if len(Z)==9:
                    del Z[int(rng.integers(9))]
                    if rep%3==0:del Z[int(rng.integers(8))]
                opts=[a for a in labels if all(tuple(sorted((a,b))) in idx for b in Z)]
                while len(Z)<9 and opts:
                    a=int(rng.choice(opts));Z.append(a)
                    opts=[b for b in opts if tuple(sorted((a,b))) in idx]
                if len(Z)==9:emit(Z)
    rr=[];cc=[];dd=[]
    def enter(j,i,v):
        rr.append(i);cc.append(j);dd.append(v)
    # Normalize surviving six-mask mass, so the 13-equivalent edge objective
    # is  C(13,2)/15 * sum_M e(M)z_M. Dually priced bounds here are NOT global.
    c=[]
    for j,((m,t,H),T) in enumerate(zip(GS,HH)):
        Z=math.comb(13,6)-t
        enter(j,0,Z)
        for k,v in T.items():enter(j,idx[k],v)
        c.append((m.bit_count()*math.comb(11,4)-15*t)*78/15)
    pops=sorted(profiles)
    for h,X in enumerate(pops,len(GS)):
        for k,v in pc(X).items():enter(h,idx[k],-v)
        c.append(0)
    A=coo_matrix((dd,(rr,cc)),shape=(1+len(keys),len(c))).tocsc()
    rhs=np.zeros(A.shape[0]);rhs[0]=1
    z=linprog(c,A_eq=A,b_eq=rhs,method="highs",options={"time_limit":22})
    print("projection",level,"matrix",A.shape,"status",z.message,flush=True)
    if z.success:
        nz=np.flatnonzero(z.x>1e-12)
        print("projected 13-edge objective",z.fun,"positive",len(nz),
              "hosts",[(hex(GS[j][0]),GS[j][1]) for j in nz if j<len(GS)],flush=True)
        if level>=2 or (level==1 and len(nz)<260):
            import sympy as sp
            from sympy.polys.matrices import DomainMatrix
            from fractions import Fraction
            aug=np.column_stack((A[:,nz].toarray(),rhs.astype(np.int64))).astype(np.int64)
            if len(nz)>550:
                print("basis too large for dense recovery",flush=True);return
            R,d,piv=DomainMatrix.from_Matrix(sp.Matrix(aug)).rref_den()
            assert tuple(piv)==tuple(range(len(nz)))
            R=R.to_Matrix()
            w=[Fraction(int(R[j,-1]),int(d)) for j in range(len(nz))]
            assert min(w)>=0 and all(sum(int(aug[i,j])*v for j,v in enumerate(w))==int(aug[i,-1]) for i in range(len(rhs)))
            val=sum(Fraction((GS[j][0].bit_count()*330-15*GS[j][1])*78,15)*v for j,v in zip(nz,w) if j<len(GS))
            print("EXACT level",level,"13-edge objective",val,flush=True)
            if level==3:
                print("full certificate",[(hex(GS[j][0]) if j<len(GS) else pops[j-len(GS)],str(v)) for j,v in zip(nz,w)],flush=True)
    return z.success

if attempt(0,0) and attempt(1,0) and attempt(2,45000):
    attempt(3,65000)
```
