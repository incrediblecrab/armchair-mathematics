```python
from math import comb, log2
from collections import Counter
import itertools, time
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint

# Enumerate integral quartics (up to junta bound 32) and quintics (up to 9 bits).
# H3 has the given endpoint values and first derivatives. All remaining freedom
# is x^2(1-x)^2 times an integral constant or an integral affine polynomial.
def profiles(d,N):
    ell = np.array([[comb(N-k,j-k) if j>=k else 0 for k in range(d+1)]
                    for j in range(N+1)],dtype=np.int64)
    cap = ell[:,0]
    for u,v in itertools.product(range(2),repeat=2):
        for s,t in itertools.product(range(min(N,d*d)+1),repeat=2):
            a,b=(1-2*u)*s,(2*v-1)*t
            H=[u,a,3*(v-u)-2*a-b,b+a-2*(v-u)]
            mid=sum(z*(2**(d-k)) for k,z in enumerate(H))
            batch=[]
            for m in range(1,2**d): # m=0,2^d force a constant
                if d==4:
                    A=m-mid
                    batch.append(H[:2]+[H[2]+A,H[3]-2*A,A])
                else:
                    # N_2 = binom(N,2)u + (N-1)a + H[2]+A
                    offset=comb(N,2)*u+(N-1)*a+H[2]
                    for A in range(-offset,comb(N,2)-offset+1):
                        B=m-mid-2*A
                        batch.append(H[:2]+[H[2]+A,H[3]+B-2*A,A-2*B,B])
            cs=np.array(batch,dtype=np.int64)
            layers=cs@ell.T
            for c in cs[np.all((layers>=0)&(layers<=cap),axis=1)]:
                if c[-1] != 0:
                    yield tuple(map(int,c))
            # Degree drops on the diagonal need not correspond to table degree
            # drops. For d=4,5 also check such lower diagonals.
            for c in cs[(cs[:,-1]==0)&np.all((layers>=0)&(layers<=cap),axis=1)]:
                yield tuple(map(int,c))

def counts(c,n):
    return tuple(sum(c[k]*comb(n-k,j-k) for k in range(min(len(c)-1,j)+1))
                 for j in range(n+1))
def feasible(c,n):
    return all(0<=a<=comb(n,j) for j,a in enumerate(counts(c,n)))
def numwin(c,d):
    e=list(c); e[1]-=1
    for z in np.roots(e[::-1]):
        if abs(z.imag)<1e-8 and 1e-8<z.real<1-1e-8:
            p=z.real
            slope=sum(k*c[k]*p**(k-1) for k in range(1,len(c)))
            if slope*slope>d+1e-8:
                return p,slope

candidates=[]
for d,N in [(4,32),(5,9)]:
    hist=Counter(); seen=0; sample={}
    for c in profiles(d,N):
        seen+=1
        w=numwin(c,d)
        if w is None: continue
        lo,hi=d,N
        while lo<hi:
            n=(lo+hi)//2
            if feasible(c,n): hi=n
            else: lo=n+1
        hist[lo]+=1
        if lo not in sample:
            sample[lo]=(c,tuple(round(z,5) for z in w))
        if lo<=9:
            candidates.append((lo,d,c,w))
    print("degree",d,"layer-feasible polynomials",seen,"numerical wins by first arity",sorted(hist.items()),flush=True)
    print("sample for each first arity",sample,flush=True)

# Try to realize the numerically winning profiles, with the full table constrained
# by vanishing of every Walsh coefficient above degree d. Fix layer 1 by symmetry.
start=time.monotonic()
def realize(d,c,n,budget):
    N=1<<n
    levels=[i.bit_count() for i in range(N)]
    C=counts(c,n)
    lo=np.zeros(N); hi=np.ones(N); rows=[]; rhs=[]
    for j in range(n+1):
        ids=[i for i in range(N) if levels[i]==j]
        if C[j] in (0,len(ids)) or j==1:
            lo[ids]=hi[ids]=[int(i<C[j]) for i in range(len(ids))]
        else:
            rows.append([int(k==j) for k in levels]);rhs.append(C[j])
    for s in range(N):
        if levels[s]>d:
            rows.append([1-2*((s&i).bit_count()%2) for i in range(N)])
            rhs.append(0)
    A=np.array(rows,dtype=float); b=np.array(rhs)
    unknown=np.flatnonzero(hi!=lo); b=b-A@lo
    r=milp(np.zeros(len(unknown)),integrality=np.ones(len(unknown)),
           bounds=Bounds(0,1),constraints=LinearConstraint(A[:,unknown],b,b),
           options={'time_limit':budget})
    if r.x is not None:
        bits=lo.astype(int); bits[unknown]=np.rint(r.x).astype(int)
        assert np.all(A@bits==rhs)
        return 'SAT',hex(sum(int(v)<<i for i,v in enumerate(bits)))
    return {2:'infeasible',1:'timeout'}.get(r.status,'other'),None

def conjugate(c):
    return tuple((1 if j==0 else 0) - (-1)**j*sum(comb(k,j)*c[k] for k in range(j,len(c)))
                 for j in range(len(c)))
jobs=[]
for n0,d,c,w in candidates:
    if c>conjugate(c):continue
    for n in range(n0,10):
        C=counts(c,n)
        ambiguity=sum(log2(comb(comb(n,j),v)) for j,v in enumerate(C) if j!=1)
        jobs.append((n,ambiguity,d,c,w))
status=Counter()
for n,_,d,c,w in sorted(jobs):
    if time.monotonic()-start>135: break
    st,mask=realize(d,c,n,2.0)
    status[n,d,st]+=1
    if mask:
        print("FOUND",n,d,c,w,mask,flush=True)
        break
print("MILP outcomes, numerical candidate screen:",sorted(status.items()),"total jobs",len(jobs))
```
