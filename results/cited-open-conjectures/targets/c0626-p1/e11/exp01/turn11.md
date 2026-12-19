```python
from collections import Counter
from functools import lru_cache
from itertools import permutations
from math import comb, factorial, gcd
from time import monotonic
import numpy as np
from scipy.optimize import linprog

# Test the whole projection at once for affinely independent doubled
# points. Unlike the preceding character test, distinguish selecting
# zero, one, or two copies of every doubled point. Avoidance forces
# EACH occupancy-profile coefficient at a forbidden length to vanish.
# No bound on R or on the locations of the simple points is imposed.
start = monotonic()
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def compositions(n):
    return [(n-i-j,i,j) for i in range(n+1) for j in range(n-i+1)]

@lru_cache(None)
def double_layers(p):
    # Fourier phase lanes for choosing i double points once and j twice.
    # Omit 2^i until the end: it is constant for this profile.
    A={(0,0):(1,0,0)}
    for t,b in enumerate(p):
        for _ in range(b):
            nxt={}
            for (i,j),v in A.items():
                for di,dj,h in ((0,0,0),(1,0,t),(0,1,2*t)):
                    w=nxt.setdefault((i+di,j+dj),[0,0,0])
                    for u in range(3): w[(u+h)%3]+=v[u]
            A=nxt
    return A

@lru_cache(None)
def single_layers(p):
    A=[(1,0,0)]
    for t,b in enumerate(p):
        for _ in range(b):
            A.append((0,0,0))
            for j in range(len(A)-1,0,-1):
                A[j]=tuple(A[j][u]+A[j-1][(u-t)%3] for u in range(3))
    return A

@lru_cache(None)
def histograms(d,s):
    # One variable per orbit under all six affine relabelings of F3.
    ret=[]
    for p in compositions(d):
        if tuple(sorted(p)) != p: continue
        for w in compositions(s):
            if (2*(p[1]-p[2])+w[1]-w[2])%3: continue
            if any(tuple(w[h] for h in pi)<w
                   for pi in permutations(range(3)) if tuple(p[h] for h in pi)==p):
                continue
            ret.append((p,w))
    return ret

def tr(a,b):
    return 3*sum(a[i]*b[-i%3] for i in range(3))-sum(a)*sum(b)

def system(n,d,coremarg):
    s=n-2*d; H=histograms(d,s)
    A=[]; b=[]; names=[]
    def add(vals,rhs,name):
        vals=list(map(int,vals)); rhs=int(rhs)
        g=abs(rhs)
        for z in vals: g=gcd(g,abs(z))
        if g:
            A.append([z//g for z in vals]); b.append(rhs//g); names.append(name)
    for p,q in sorted(coremarg.items()):
        add([int(h==p) for h,w in H],q,("core directions",p))
    for p in sorted(set(h for h,w in H)-set(coremarg)):
        add([int(h==p) for h,w in H],0,("missing core coloring",p))

    # Mixed same-class moments for distinct support points. Up to three
    # such points are affinely independent since the support is a cap.
    for t in (2,3):
        for i in range(t):
            j=t-i
            add([sum(C(p[k],i)*C(w[k],j) for k in range(3)) for p,w in H],
                C(d,i)*C(s,j)*(3**(8-t)-1)//2,("mono",i,j))
    forbidden={3,15,27} if n==30 else {3,6,12,15,21,24}
    for l in sorted(forbidden):
        if 2*l>n: continue  # complement in the zero-total A
        for i in range(d+1):
            for j in range(d+1-i):
                k=l-i-2*j
                if not 0<=k<=s: continue
                add([tr(double_layers(p)[i,j],single_layers(w)[k]) for p,w in H],
                    -C(d,i)*C(d-i,j)*C(s,k),("zero",i,j,k))
    return A,b,H,names

def independent_marg(d):
    ret=Counter()
    for p in compositions(d):
        count=3**(8-d)*factorial(d)
        for j in p: count//=factorial(j)
        if max(p)==d: count-=1
        ret[tuple(sorted(p))]+=count
    assert all(v%6==0 for v in ret.values())
    return {p:v//6 for p,v in ret.items()}

def check(n,d,coremarg):
    A,b,H,names=system(n,d,coremarg)
    assert sum(coremarg.values())==1093
    a=np.array(A,float); y=np.array(b,float)
    scale=np.maximum(1,np.maximum(np.max(abs(a),axis=1),abs(y)))
    a/=scale[:,None]; y/=scale
    # Exact Farkas certificate: every projective-direction multiplicity
    # is nonnegative, and their sum is exactly 1093.
    den=10**14
    def certify_infeasible():
        sol=linprog(y,A_ub=-a.T,b_ub=np.zeros(len(H)),bounds=(-1,1),method="highs")
        if not sol.success: return None
        mult=[round(float(t)*den) for t in sol.x/scale]
        delta=sum(t*z for t,z in zip(mult,b))-1093*min(
            sum(t*r[j] for t,r in zip(mult,A)) for j in range(len(H)))
        if delta>=0: return None
        return delta,[(name,t) for name,t in zip(names,mult) if t]
    # The preceding test only used sparsity <=2. Test whether a class
    # is forced to be completely absent, too. Bounds below are rigorous
    # integer lower bounds, regardless of integrality of the LP optimum.
    ans={}
    for cut in (0,1,2):
        obj=[int(min(2*p[k]+w[k] for k in range(3))<=cut) for p,w in H]
        r=linprog(obj,A_eq=a,b_eq=y,bounds=(0,None),method="highs")
        if not r.success:
            cert=certify_infeasible()
            assert cert is not None,("no exact certificate",n,d,r.message)
            return "excluded",cert
        z=[round(float(t)*den) for t in r.eqlin.marginals/scale]
        error=max([0]+[sum(t*row[j] for t,row in zip(z,A))-o*den for j,o in enumerate(obj)])
        lb=sum(v*t for v,t in zip(b,z))-1093*error
        ans[cut]=max(0,-((-lb)//den))
    return "not excluded; certified minimum #sparse projective directions",ans

for n,d in ((27,5),(27,6),(30,7)):
    M=independent_marg(d)
    assert sum(M.values())==1093
    ans=check(n,d,M)
    print("length/doubles/singles",n,d,n-2*d,"independent core",ans,
          "elapsed",round(monotonic()-start,1),flush=True)

# Also enumerate every dependent doubled-point core by its affine
# relation code. Enumerate subspaces of the sum-zero hyperplane in
# F3^d; reject supports of size <=3. The cap bound four in F3^2
# means affine rank >=3 here (so relation dimension <=d-4).
# Only the coloring marginal matters to this test; process equal ones
# just once, without assuming that their geometric cores are isomorphic.
@lru_cache(None)
def dual_data(d):
    rows=np.array(compositions(d),np.int16)
    labels={tuple(x):i for i,x in enumerate(rows)}
    allv=np.indices((3,)*d,dtype=np.int8).reshape(d,-1).T
    hist=np.stack([(allv==i).sum(axis=1) for i in range(3)],axis=1)
    hid=np.array([labels[tuple(sorted(h))] for h in hist],np.int16)
    return rows,allv,hid

def dependent_marginals(d):
    from itertools import combinations
    rows,allv,hid=dual_data(d)
    ns=Counter(); examples={}; limit=d-1
    for k in range(1,d-3):
        uv=np.indices((3,)*k,dtype=np.int8).reshape(k,-1).T
        for piv in combinations(range(limit),k):
            free=[(i,j) for i in range(k) for j in range(piv[i]+1,limit) if j not in piv]
            # Batch all RREF matrices with these pivot columns.
            grids=np.indices((3,)*len(free),dtype=np.int8).reshape(len(free),-1).T if free else [()]
            for lo in range(0,len(grids),128):
                g=grids[lo:lo+128]
                M=np.zeros((len(g),k,d),np.int8)
                for i,j in enumerate(piv): M[:,i,j]=1
                for t,(i,j) in enumerate(free): M[:,i,j]=g[:,t]
                M[:,:,-1]=-M[:,:,:-1].sum(axis=2)%3
                words=uv[1:]@M%3
                for rel in M[np.all(np.count_nonzero(words,axis=2)>=4,axis=1)]:
                    cols=np.all((allv@rel.T)%3==0,axis=1)
                    counts=np.bincount(hid[cols],minlength=len(rows)).astype(int)
                    counts*=3**(8-(d-k))
                    mono=next(i for i,row in enumerate(rows) if tuple(row)==(0,0,d))
                    counts[mono]-=3
                    assert not (counts%6).any() and counts.sum()==6558
                    key=tuple(map(int,counts//6))
                    ns[k,key]+=1
                    examples.setdefault(key,rel.tolist())
    return rows,ns,examples

for n,d in ((27,5),(27,6),(30,7)):
    rows,ns,examples=dependent_marginals(d)
    summ=Counter(); spreads=Counter(); first={}
    for key in examples:
        M={tuple(map(int,p)):z for p,z in zip(rows,key) if z}
        verdict,detail=check(n,d,M)
        k=next(i for i,kk in ns if kk==key)
        summ[k,verdict]+=1
        if verdict=="excluded":
            first.setdefault(k,(examples[key],detail[0]))
        else:
            spreads[k,tuple(detail.values())]+=1
    print("dependent length/doubles",n,d,"concrete relation spaces by dimension",
          sorted(Counter({i:sum(v for (j,key),v in ns.items() if j==i) for i,key in ns}).items()),
          "distinct spectra decisions",dict(summ),"sparsity bounds",dict(spreads),
          "first exclusions (relation and exact Farkas gap numerator)",first,
          "elapsed",round(monotonic()-start,1),flush=True)
```
