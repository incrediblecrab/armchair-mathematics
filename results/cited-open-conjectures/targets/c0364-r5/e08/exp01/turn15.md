```python
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction
from hashlib import sha256
from math import lcm
from time import monotonic
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# In a hypothetical small generator fiber, use its LEXICOGRAPHICALLY
# LEAST integral hive as anchor. All feasible lex-decreasing moves are
# forbidden individually. Eliminate forced flats before enumerating
# moves: free coordinates may have mixed signs, rather than a single
# binary sign on all 21 interior vertices.
start=monotonic()
V=[(i,j) for i in range(9) for j in range(9-i)]
vi={p:k for k,p in enumerate(V)}
inter=[vi[i,j] for i,j in V if i*j and i+j<8]
D=[]
for (a,b),(c,d) in [((1,0),(0,1)),((0,1),(-1,1)),((-1,1),(-1,0))]:
    for i,j in V:
        corners=[(i,j),(i+a,j+b),(i+c,j+d),(i+a+c,j+b+d)]
        if all(p in vi for p in corners):
            row=np.zeros(45,np.int32);row[[vi[p] for p in corners]]=[-1,1,1,-1];D.append(row)
D=np.array(D)
E=np.zeros((3,8,45),dtype=np.int32)
for f,side in enumerate([[(i,0) for i in range(9)],[(8-i,i) for i in range(9)],[(0,i) for i in range(9)]]):
    for j in range(8):
        E[f,j,vi[side[j+1]]]=1;E[f,j,vi[side[j]]]=-1
pairs=defaultdict(list)
for i,j in combinations(range(84),2):
    pairs[(D[i]+D[j]).tobytes()].append((i,j))
balances=[(a,b,c,d) for g in pairs.values() for (a,b),(c,d) in combinations(g,2)]
gaps=[pairs[(E[f,k]-E[f,k+1]).tobytes()] for f in range(3)
      for j in range(7) for k in [6-j if f==2 else j]]
assert len(inter)==21 and D.shape==(84,45) and all(gaps)

def lr2(a,b,v):
    if any(x>y for x,y in zip(a,v)): return 0
    cells=[(i,j) for i in range(len(v)) for j in range(v[i]-1,a[i]-1,-1)]
    idx={p:k for k,p in enumerate(cells)}
    top=[idx.get((i-1,j),-1) for i,j in cells]; right=[idx.get((i,j+1),-1) for i,j in cells]
    w=[0]*len(cells);used=[0]*len(b)
    def dfs(k,lim):
        if k==len(cells):return 1
        lo=w[top[k]]+1 if top[k]>=0 else 0
        hi=min(cells[k][0],len(b)-1,w[right[k]] if right[k]>=0 else len(b))
        ans=0
        for z in range(lo,hi+1):
            if used[z]>=b[z] or (z and used[z]>=used[z-1]):continue
            used[z]+=1;w[k]=z;ans+=dfs(k+1,lim-ans);used[z]-=1
            if ans==lim:break
        return ans
    return dfs(0,2)

subs=np.array([[(m>>j)&1 for j in range(8)] for m in range(256)],dtype=np.int32)
ES=subs@E
horn=[]
for r in range(1,8):
    items=[];by=defaultdict(list)
    for I in combinations(range(8),r):
        p=tuple(i-j for j,i in reversed(tuple(enumerate(I))))
        item=(sum(1<<j for j in I),p);items.append(item);by[sum(p)].append(item)
    for pos,(i,a) in enumerate(items):
        for j,b in items[pos:]:
            for k,v in by[sum(a)+sum(b)]:
                if lr2(a,b,v,2) if False else lr2(a,b,v)==1:
                    horn.append((i,j,k))
                    if i!=j:horn.append((j,i,k))
assert len(set(horn))==len(horn)==8499
hc=[]
for i,j,k in sorted(horn):
    row=ES[0,i]+ES[1,j]-ES[2,k]
    z=linprog(np.zeros(84),A_eq=D.T,b_eq=row,bounds=(0,None),method="highs")
    assert z.success
    v=np.rint(z.x).astype(np.int32)
    assert v.min()>=0 and np.array_equal(v@D,row)
    hc.append(sum(1<<int(i) for i in np.flatnonzero(v)))

K=4
def lit(i,k):return 84*(k-1)+i+1
def ids(m):
    while m:
        l=m&-m;yield l.bit_length()-1;m-=l
base=[]
for i in range(84):
    base.extend([[-lit(i,k),lit(i,k-1)] for k in range(2,K+1)])
for a,b,c,d in balances:
    for a,b,c,d in ((a,b,c,d),(c,d,a,b)):
        # a+b=c+d, with exact finite-threshold implications:
        # a>=i and b>=j implies c>=k or d>=i+j+1-k.
        for i in range(K+1):
            for j in range(K+1):
                for k in range(max(1,i+j+1-K),min(i+j,K)+1):
                    l=i+j+1-k
                    base.append(([-lit(a,i)] if i else [])+([-lit(b,j)] if j else [])+
                                [lit(c,k),lit(d,l)])

def test(t):
    support=t[0]|(t[1]<<7)|(t[2]<<14)
    zero=set()
    for i,g in enumerate(gaps):
        if not (support>>i)&1:
            for a,b in g:zero.update((a,b))
    while True:
        n=len(zero)
        for a,b,c,d in balances:
            if a in zero and b in zero:zero.update((c,d))
            if c in zero and d in zero:zero.update((a,b))
        if n==len(zero):break
    fixed=sorted(zero)
    N=sp.Matrix(D[fixed][:,inter]).nullspace()
    n=len(N)
    if n>11:
        print(t,"dimension after forced-flat elimination",n,"not attempted",flush=True);return
    den=lcm(*(int(x.q) for v in N for x in v))
    B=np.array([[int(den*x) for x in v] for v in N],dtype=np.int32)
    dx=B@D[:,inter].T
    assert np.all(dx[:,fixed]==0)
    active=((1<<84)-1)^sum(1<<i for i in zero)
    hs=[]
    for h in sorted({h&active for h in hc},key=lambda x:(x.bit_count(),x)):
        if not any((g&h)==g for g in hs):hs.append(h)
    cl=list(base)+[[lit(i,1) for i in ids(h)] for h in hs]+[[-lit(i,1)] for i in fixed]
    for i,g in enumerate(gaps):
        if support>>i&1:
            cl.extend([[lit(a,1),lit(b,1)] for a,b in g])
    # Moves with entries in {-1,0,1} on the nullspace free coordinates.
    # An integral move v is feasible exactly when each slack >= -D v.
    # One representative per *direction*, not per threshold clause:
    # distinct moves with identical deficits must count separately.
    nextid=84*K;up=[];down=0;total=0
    p3=np.array([3**i for i in range(n)],dtype=np.int64)
    for lo in range(0,3**n,4096):
        X=((np.arange(lo,min(lo+4096,3**n))[:,None]//p3)%3-1).astype(np.int32)
        X=X[np.any(X!=0,axis=1)]
        coords=X@B
        ok=np.all(coords%den==0,axis=1)
        coords=coords[ok]//den; Q=coords@D[:,inter].T
        for p,q in zip(coords,Q):
            if q.min() < -K:continue
            deficit=[-lit(int(i),-int(q[i])) for i in np.flatnonzero(q<0)]
            assert deficit
            if p[np.flatnonzero(p)[0]]<0:
                cl.append(deficit);down+=1
            else:
                nextid+=1;up.append(nextid);cl.append(deficit+[nextid])
            total+=1
    aux=CardEnc.atmost(up,bound=2,top_id=nextid,encoding=EncType.seqcounter)
    cl.extend(aux.clauses)
    fp=sha256()
    for c in cl:fp.update(np.array([*c,0],dtype="<i4").tobytes())
    print(t,"free dimension",n,"forced zero",len(zero),"Horn clauses",len(hs),
          "lex forbids",down,"other moves",len(up),"CNF hash",fp.hexdigest(),flush=True)
    begun=monotonic();st=Counter();sample=None
    with Solver(name="g4",bootstrap_with=cl) as s:
        for iteration in range(160):
            if monotonic()-begun>26:break
            s.conf_budget(18000)
            sat=s.solve_limited()
            if sat is False:
                print("  UNSAT: full unbounded support four-certified",dict(st),flush=True);return
            if sat is None:
                st["conflict_budget"]+=1;continue
            model=s.get_model()
            h=np.array([sum(model[lit(i,k)-1]>0 for k in range(1,K+1)) for i in range(84)],dtype=np.int32)
            ix=np.flatnonzero(h<K)
            DD=np.vstack((D,-D[ix]));rhs=np.r_[h,-h[ix]]
            z=linprog(np.zeros(45),A_ub=-DD,b_ub=-rhs,bounds=(None,None),method="highs")
            if z.success:
                # A feasible real threshold profile is not a small fiber.
                # Print a checked integral lift when direct rounding works.
                p=np.rint(z.x).astype(np.int64)
                integral=bool(np.all(DD@p>=rhs))
                sample=(h.tolist(),(E@p).tolist() if integral else None)
                st["realizable_profile"]+=1;break
            assert z.status==2
            y=linprog(np.ones(len(DD)),A_eq=np.vstack((DD.T,rhs)),b_eq=[0]*45+[1],
                      bounds=(0,None),method="highs")
            assert y.success
            nz=np.flatnonzero(y.x>1e-8)
            f=[Fraction(float(y.x[i])).limit_denominator(100000) for i in nz]
            dd=lcm(*(x.denominator for x in f));num=[int(x*dd) for x in f]
            assert min(num)>0 and all(sum(k*int(DD[j,i]) for k,j in zip(num,nz))==0 for i in range(45))
            assert sum(k*int(rhs[j]) for k,j in zip(num,nz))>0
            cut=[]
            for j in nz:
                if j<84:
                    if h[j]:cut.append(-lit(int(j),int(h[j])))
                else:
                    i=int(ix[j-84]);cut.append(lit(i,int(h[i])+1))
            s.add_clause(cut);st["exact_Farkas_cuts"]+=1
    print("  unresolved",dict(st),"realizable sample",sample,"seconds",round(monotonic()-begun,1),flush=True)

for t in [(8,127,127),(23,83,105),(14,31,122),(5,63,127),(10,42,127),(9,47,63)]:
    if monotonic()-start>225:break
    test(t)
```
