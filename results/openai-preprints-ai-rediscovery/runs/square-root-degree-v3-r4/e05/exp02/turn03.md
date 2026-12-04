```python
from fractions import Fraction as Q
from itertools import permutations
from collections import Counter
import numpy as np
from scipy.optimize import linprog, milp, Bounds, LinearConstraint
from scipy.sparse import csc_matrix

F = 0x8007135715371ffe
G = 0x742e1db8e2478bd1
H = 0x053f8111777e035f
full = (1<<64)-1
xs = range(64)
T = [6-2*x.bit_count() for x in xs]
def orient(a,h):
    return sum(((a>>(x^h))&1)<<x for x in xs)
def perm(a,p):
    return sum(1<<sum(((x>>i)&1)<<p[i] for i in range(6)) for x in xs if a>>x&1)
matches = [(k,p,b) for k in (0,63) for p in permutations(range(6))
           for b in (0,1) if perm(orient(H,16^k),p) == F^(full*b)]
print("exception maps to named orientation (global reversal, permutation, output negation)",
      len(matches), matches[:1], flush=True)

def spaces(U=(0,),p=0):
    yield U,p
    for j in range(p.bit_length(),6):
        for v in range(1<<j,2<<j):
            if not v&p:
                yield from spaces(U+tuple(x^v for x in U),p|(1<<j))
allcols = []
for U,p in spaces():
    axis = all(u&p==u for u in U)
    for a in xs:
        if a&p: continue
        X = tuple(a^v for v in U)
        m,r = divmod(sum(T[x] for x in X),len(X))
        assert not r
        allcols.append((sum(1<<x for x in X),X,axis,m*m))

def pair_residual(a,remaining):
    # Quantile pairing is applied separately to each color of the residual
    # measure. Splitting fractional point masses gives feasible pair columns.
    charge = Q(0)
    for b in range(2):
        seq = sorted((T[x],remaining[x]) for x in xs if (a>>x)&1==b and remaining[x])
        inv = seq[::-1]
        l=r=0
        if not seq: continue
        u,v = seq[0][1],inv[0][1]
        while l<len(seq):
            w = min(u,v)
            charge += w*Q((seq[l][0]+inv[r][0])**2,4)
            u-=w
            v-=w
            if u==0:
                l+=1
                if l<len(seq): u=seq[l][1]
            if v==0:
                r+=1
                if r<len(seq): v=inv[r][1]
        assert r==len(seq)
    return charge

def run(a,axis,search_partition=True):
    cols = [c for c in allcols if (c[2] or not axis) and a&c[0] in (0,c[0])]
    sz = np.array([len(c[1]) for c in cols])
    cost = [len(X)*((7-len(X).bit_length()) if axis else m2) for _,X,_,m2 in cols]
    ptr=[0]
    rows=[]
    for _,X,_,_ in cols:
        rows.extend(X)
        ptr.append(len(rows))
    mat=csc_matrix((np.ones(len(rows)),rows,ptr),shape=(64,len(sz)))
    def lin(c,M):
        res=linprog(c,A_eq=M,b_eq=np.ones(64),bounds=(0,None),method='highs-ds')
        assert res.success
        return res
    sol=lin(cost,mat)
    rat=lambda v: Q(float(v)).limit_denominator(10**7)
    if a==F and not axis:
        y=[-2-3*(1-2*((a>>x)&1))*T[x]+8*(x in (0,63)) for x in xs]
    elif a==F and axis:
        y=[[6,2,4,6,4,2,6][x.bit_count()] for x in xs]
    elif axis and all(c>=5*s for c,s in zip(cost,sz)):
        y=[5]*64
    else:
        y=[rat(v) for v in sol.eqlin.marginals]
    slack=[c-sum(y[x] for x in X) for c,(_,X,_,_) in zip(cost,cols)]
    assert min(slack)>=0 and abs(sol.fun-float(sum(y)))<1e-6
    tight=[j for j,s in enumerate(slack) if not s]
    M=mat[:,tight]
    # Minimize non-pair flats; a residual pair coupling can be given implicitly.
    obj=np.array([1 if axis else int(sz[j]>2) for j in tight],dtype=float)
    res=lin(obj,M)
    z=[rat(v) for v in res.x]
    if search_partition:
        ires=milp(obj,integrality=np.ones(len(obj)),
                  bounds=Bounds(0,1),constraints=LinearConstraint(M,1,1),
                  options={'time_limit':15})
        if ires.x is not None and np.max(np.abs(ires.x-np.rint(ires.x)))<1e-7:
            z=[Q(round(v)) for v in ires.x]
            print("  integral partition found", flush=True)
    cov=[Q(0)]*64
    rema=[Q(1)]*64
    large=[]
    part=[]
    total=extra=0
    for j,w in zip(tight,z):
        if not w: continue
        assert w>0
        mask,X,_,m2=cols[j]
        total+=w*cost[j]
        part.append((mask,w))
        for x in X: cov[x]+=w
        if len(X)>2:
            extra+=w*cost[j]
            large.append((mask,w))
            for x in X: rema[x]-=w
    assert cov==[1]*64 and total==sum(y)
    print(hex(a),"axis" if axis else "affine","optimum",Q(total,64),
          "mono flat sizes",sorted(Counter(map(int,sz)).items()),flush=True)
    if axis:
        print("  primal",[(hex(m),str(w)) for m,w in part])
        print("  dual",y if len(set(y))!=1 else y[0])
    else:
        q=pair_residual(a,rema)
        assert q+extra==total
        print("  size>2 exceptions",[(hex(m),str(w)) for m,w in large])
        print("  exception cost, residual pair cost (unnormalized)",extra,q)
        if a!=F: print("  dual",','.join(map(str,y)))
    print(flush=True)

for a,axis in [(F,False),(F,True),(G,True),(G,False)]:
    run(a,axis)
```
