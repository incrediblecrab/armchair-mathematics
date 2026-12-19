```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"
import itertools as I, math, time
from collections import Counter
from fractions import Fraction
import numpy as np
from pysat.solvers import Solver
from pysat.card import CardEnc, EncType

# Primal test at <=87. Reorder individual six-sets of a genuine K6-free
# blue graph. This keeps ALL symmetrized gap-blind inequalities. Try also
# to keep the full 80-class moments at as many ordered root types as possible.
C = math.comb
p = list(I.combinations(range(6),2))
P = {ij:h for h,ij in enumerate(p)}
def pair(i,j): return (i,j) if i<j else (j,i)
ap = sum(1<<P[pair(i,j)] for i,j in zip((0,5,1,4,2),(5,1,4,2,3)))
ids = np.arange(32768,dtype=np.int32)
pop = np.array([m.bit_count() for m in range(32768)])
bad = (ids & ap)==ap
five = [sum(1<<P[e] for e in I.combinations(s,2)) for s in I.combinations(range(6),5)]
allowed = ~bad & np.logical_and.reduce([(ids&t)!=0 for t in five])

def instance(n):
    E=list(I.combinations(range(n),2)); ix={e:i for i,e in enumerate(E)}
    sub=np.array([[ix[s[i],s[j]] for i,j in p] for s in I.combinations(range(n),6)])
    return E,ix,sub
E,ix,sub=instance(13)
shift=1<<np.arange(15)
def sixes(m,n=13):
    EE,ii,ss=(E,ix,sub) if n==13 else instance(n)
    bits=np.array([(m>>k)&1 for k in range(len(EE))],dtype=np.int32)
    return bits[ss]@shift
best=None
def consider(m):
    global best
    ms=sixes(m)
    assert m.bit_count()<=49 and max(ms)<32767 and all(np.all(ms&t) for t in five)
    assert all(any(m>>ix[e]&1 for e in I.combinations(s,2)) for s in I.combinations(range(13),3))
    b=ms[bad[ms]]
    score=tuple(np.bincount(pop[b],minlength=16))+(m.bit_count(),)
    if best is None or score<best[0]:
        best=(score,m)

seed=int("32aea9f5595a77d77fd0",16)
consider(seed)
rng=np.random.default_rng(515)
adj=np.zeros((13,13),dtype=int)
for k,(i,j) in enumerate(E):adj[i,j]=adj[j,i]=seed>>k&1
ii,jj=np.array(E).T
for _ in range(1500):
    pi=rng.permutation(13)
    m=sum(1<<int(k) for k in np.flatnonzero(adj[pi[ii],pi[jj]]))
    consider(m)

# Require every violating AP to be very dense, while prohibiting K6.
# Add only witnessed missing-edge subsets. The conflict budget is not a proof.
base=[[1+ix[e] for e in I.combinations(s,2)] for s in I.combinations(range(13),3)]
base.extend([-(row+1) for row in sub])
card=CardEnc.atmost(list(range(1,79)),49,top_id=78,encoding=EncType.seqcounter)
t0=time.monotonic()
for d in (1,2,3):
    beg=time.monotonic(); models=0; extra=set()
    with Solver(name="cadical195",bootstrap_with=base+card.clauses) as so:
        while time.monotonic()-beg<22:
            so.conf_budget(3000)
            hit=so.solve_limited()
            if hit is False:break
            if hit is not True:continue
            bits=set(so.get_model());m=sum(1<<k for k in range(78) if k+1 in bits)
            consider(m);models+=1
            ms=sixes(m)
            wrong=np.flatnonzero(bad[ms] & (pop[ms]<15-d))
            if not len(wrong):
                print("SAT dense-exception host",d,hex(m),m.bit_count(),flush=True)
                break
            for j in wrong:
                missing=[int(sub[j,k])+1 for k in range(15) if not(ms[j]>>k&1)]
                anti=[-1-int(sub[j,k]) for k in range(15) if ap>>k&1]
                for U in I.combinations(missing,d+1):
                    key=(int(j),U)
                    if key not in extra:so.add_clause(anti+list(U));extra.add(key)
    print("density search",d,"models",models,"learned pattern clauses",len(extra),flush=True)
    if not any(best[0][:15-d]):break

m13=best[1]
red12=int("55295ebbc1a0570",16)
m12=((1<<66)-1)^red12
assert np.all(allowed[sixes(m12,12)])
E25,idx25,sub25=instance(25)
B=np.array([((m12>>list(I.combinations(range(12),2)).index((i,j)))&1) if j<12
            else ((m13>>ix[i-12,j-12])&1) if i>=12 else 0 for i,j in E25],dtype=np.int32)
h0=np.bincount(B[sub25]@shift,minlength=32768)
exceptions=np.flatnonzero(bad & (h0>0))
print("blue block masks",hex(m12),hex(m13),"edges",int(B.sum()),
      "forbidden six-sets by edge count",dict(sorted(Counter({
          j:int(h0[bad&(pop==j)].sum()) for j in set(pop[exceptions])}).items())),flush=True)

# For each recolouring, the unsigned outsider-pair cell with a fixed
# ordered root is precisely (root mask, min(flag1,flag2), max(...)).
rootpos=list(I.combinations(range(6),4))
def cells(m):
    out=[]
    for s in rootpos:
        r=sum(((m>>P[e])&1)<<j for j,e in enumerate(I.combinations(s,2)))
        i,k=sorted(16*sum(a<v for a in s)+sum(((m>>P[pair(a,v)])&1)<<t for t,a in enumerate(s))
                   for v in range(6) if v not in s)
        out.append((r,i,k))
    return Counter(out)
perm=[[P[pair(s[i],s[j])] for i,j in p] for s in I.permutations(range(6))]
def alternatives(m):
    es=[h for h in range(15) if m>>h&1]
    return sorted({u for pi in perm if allowed[u:=sum(1<<pi[h] for h in es)]})
def diff(m,u):
    x=cells(u);x.subtract(cells(m))
    return {k:v for k,v in x.items() if v}
options={}
for m in exceptions:
    m=int(m)
    opts=[]
    for u in alternatives(m):
        delta=diff(m,u)
        roots=frozenset(r for r,i,k in delta)
        opts.append((u,roots,sum(map(abs,delta.values()))))
    assert opts
    options[m]=opts
def route(order):
    left=set();mapping={};cost=0
    for m in order:
        u,R,w=min(options[m],key=lambda t:(len(left|t[1]),len(t[1]),t[2],t[0]))
        left.update(R);mapping[m]=u;cost+=w*int(h0[m])
    return (len(left),cost),mapping
order=list(sorted(options,key=lambda m:(pop[m],-h0[m],m)))
score,mapping=route(order)
for _ in range(150):
    rng.shuffle(order)
    sc,mp=route(order)
    if sc<score:score,mapping=sc,mp
y=h0.copy()
for m,u in mapping.items():y[u]+=h0[m];y[m]-=h0[m]
assert y.sum()==177100 and y.min()>=0 and not y[~allowed].any()
edge=Fraction(int(y@pop),C(23,4));assert edge==int(B.sum())
print("replacement rule: for each listed forbidden mask replace ALL occurrences:",
      sorted(mapping.items()),flush=True)
delta=Counter()
for m,u in mapping.items():
    for k,v in diff(m,u).items():delta[k]+=int(h0[m])*v
changed=sorted({r for (r,i,k),v in delta.items() if v})
print("exact primal edge objective",edge,"root types with any changed 80-class cell",changed,
      "unchanged types",64-len(changed),flush=True)

# Find exact integer inequalities which DO reject this same joint histogram.
# If the covariance has a negative eigenvalue, rounding a sufficiently
# large multiple of an eigenvector gives a candidate with an exact check.
H=np.zeros((64,80,80),dtype=np.int64)
for m in np.flatnonzero(y):
    for (r,i,j),v in cells(int(m)).items():
        H[r,i,j]+=v*y[m];H[r,j,i]+=v*y[m]
reject=[]
for r in changed:
    A=H[r];z=int(A.sum())
    if not z:continue
    h=A.sum(axis=1)
    mu=21*h/z
    V=420*A/z+np.diag(mu)-np.outer(mu,mu)
    vals,U=np.linalg.eigh(V)
    def verify(a):
        a=list(map(int,a)); b=21*sum(v*int(t) for v,t in zip(a,h))//z
        lin=sum((v*v-(2*b+1)*v)*int(t) for v,t in zip(a,h))
        sec=sum(int(A[i,j])*a[i]*a[j] for i,j in zip(*np.nonzero(A)))
        num=420*sec+21*lin+b*(b+1)*z
        return (num,b) if num<0 else None
    tests=list(np.eye(80,dtype=int))
    tests += [np.array([int((i%16)==k) for i in range(80)]) for k in range(16)]
    for j in np.flatnonzero(vals<-1e-10)[:5]:
        u=U[:,j]/np.max(abs(U[:,j]))
        tests.extend(np.rint(q*u).astype(int) for q in (1,2,4,8,16,64,256,1024))
    hits=[]
    for a in tests:
        ans=verify(a)
        if ans:
            num,b=ans
            hits.append((np.count_nonzero(a),int(np.abs(a).sum()),b,num,[(i,int(x)) for i,x in enumerate(a) if x]))
    if hits:
        h1=min(hits)
        reject.append((r,h1[2],h1[3],z,h1[4]))
print("exactly rejected root types", [t[0] for t in reject],
      "smallest rejecting cut (r,b,numerator,denominator,sparse a)",
      min(reject,key=lambda t:(len(t[-1]),sum(abs(a) for i,a in t[-1]))) if reject else None,flush=True)

# Independent exact deletion witnesses locate the essential root types.
for sizes in ((6,6,6,7),(5,5,5,5,5)):
    labels=np.repeat(np.arange(len(sizes)),sizes)
    bb=np.array([int(labels[i]==labels[j]) for i,j in E25])
    H0=np.bincount(bb[sub25]@shift,minlength=32768)
    lost=np.flatnonzero((~allowed)&(H0>0));keep=H0.copy();keep[lost]=0
    affected=sorted({r for m in lost for r,i,j in cells(int(m))})
    print("contiguous blue cliques",sizes,"removed masks/counts",[(int(m),int(H0[m])) for m in lost],
          "after renormalization: edge objective",Fraction(20*int(keep@pop),int(keep.sum())),
          "all 80-class cuts automatic outside root types",affected,flush=True)
```
