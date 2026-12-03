```python
from itertools import product
from math import comb, gcd, lcm
from fractions import Fraction
from time import monotonic
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
import sympy as sp

# Odd n: one large block of size m, a singleton a, and a block of size b=1 or 2.
# Enumerate interval profiles along the large block. Test quadratic realizability
# only for profiles whose exact cut could improve the incumbent.
def feature(t,a,j,b):
    return [t*t,t,t*a,t*j,1,a,j,a*j] + ([j*j] if b==2 else [])

def integers(x):
    v=[Fraction(float(z)).limit_denominator(1000000) for z in x]
    D=lcm(*(z.denominator for z in v))
    v=[int(z*D) for z in v]
    g=gcd(*v)
    return [z//g for z in v]

def family(q,b,e):
    # m=2s+e. Compute the exact excess over the symmetric cut, normalized
    # by binom(m,s), once every negative interval is inside the weight grid.
    s=sp.symbols('s', integer=True, positive=True)
    @lru_cache(None)
    def B(t):
        if t==0: return sp.Integer(1)
        if t>0: return B(t-1)*(s+e-t+1)/(s+t)
        return B(t+1)*(s+t+1)/(s+e-t)
    neg={}
    terms={}
    def add(t,c):
        terms[t]=terms.get(t,0)+c
    lo=hi=0
    for a,j in product(range(2),range(b+1)):
        def f(t):
            return sum(c*z for c,z in zip(q,feature(t,a,j,b)))
        D=2+(abs(f(1)-f(0)-q[0])+abs(f(0)))//q[0]
        V={t for t in range(-D,D+1) if f(t)<0}
        neg[a,j]=V
        if V:
            l,h=min(V),max(V)
            assert len(V)==h-l+1
            lo,hi=min(lo,l-1),max(hi,h+1)
            for t in (l-1,h): add(t,comb(b,j)*(s+e-t))
    for j in range(b+1):
        for t in neg[0,j]^neg[1,j]: add(t,comb(b,j))
        if j<b:
            for a in range(2):
                for t in neg[a,j]^neg[a,j+1]: add(t,(b-j)*comb(b,j))
    n=2*s+e+b+1
    for j in range(b+2):
        t=(e+b+1)//2-j
        add(t,-n*comb(b+1,j))
        lo,hi=min(lo,t),max(hi,t)
    excess=sp.factor(sum(c*B(t) for t,c in terms.items()))
    return dict(valid_s_at_least=max(1,-lo,hi-e),excess_over_symmetric=str(excess),
                negative_t_by_a_j=[sorted(v) for v in neg.values()])

def search(n,b,budget):
    start=monotonic()
    m=n-1-b
    G=list(range(-(m//2),m-m//2+1))
    w=[comb(m,r) for r in range(m+1)]
    intervals=[()] + [tuple(G[i:h+1]) for i in range(m+1) for h in range(i,m+1)]
    p=len(intervals)
    Y=np.array([[t in v for t in G] for v in intervals],dtype=bool)
    mass=np.array(w)
    dist=(Y[:,None,:]!=Y[None,:,:])@mass
    internal=(Y[:,1:]!=Y[:,:-1])@np.array([(m-r)*w[r] for r in range(m)])
    # Column j contains both singleton settings; J indexes their interval choices.
    J=np.array(list(product(range(p),repeat=2)))
    base=internal[J].sum(axis=1)+dist[J[:,0],J[:,1]]
    rev=[intervals.index(tuple(sorted(G[0]+G[-1]-t for t in v))) for v in intervals]
    # Open bounds on twice the center of the univariate quadratic.
    left=[v[0]+v[-1]-1 if v and v[0]>G[0] else -10**8 for v in intervals]
    right=[v[0]+v[-1]+1 if v and v[-1]<G[-1] else 10**8 for v in intervals]
    F=np.array([feature(t,a,j,b) for j,a,t in product(range(b+1),range(2),G)])
    unit=np.eye(1,F.shape[1],dtype=int)
    outside=np.array([feature(t,a,j,b) for j,a,t in
                      product(range(b+1),range(2),(G[0]-1,G[-1]+1))])
    symmetric=n*comb(n,n//2)
    best=symmetric
    winner=None
    checked=0
    def consider(cols,score):
        nonlocal best,winner,checked
        # Centers are affine in a,j, so the difference along a is constant
        # and the middle center along j must interpolate the two outer ones.
        v=[J[c].tolist() for c in cols]
        if max(left[y]-right[x] for x,y in v)>=min(right[y]-left[x] for x,y in v): return
        if b==2:
            for a in range(2):
                i,j,h=(z[a] for z in v)
                if left[i]+left[h]>=2*right[j] or right[i]+right[h]<=2*left[j]: return
        sg=1-2*Y[np.array(v)].astype(int).reshape(-1)
        A=np.vstack((F*sg[:,None],unit))
        checked+=1
        # Try first to keep the negative intervals bounded as m is increased.
        for M in (np.vstack((A,outside)),A):
            res=linprog(np.zeros(M.shape[1]),A_ub=-M,b_ub=-np.ones(len(M)),
                        bounds=(None,None),method='highs')
            if res.success:
                c=integers(res.x)
                assert all(sum(x*int(y) for x,y in zip(c,row))>0 for row in M)
                best,winner=score,c
                return
        # Certify infeasibility of the unaugmented strict system exactly.
        d=linprog(np.zeros(len(A)),A_eq=np.vstack((A.T,np.ones(len(A)))),
                  b_eq=[0]*A.shape[1]+[1],method='highs')
        assert d.success
        z=integers(d.x)
        assert min(z)>=0 and max(z)>0 and all(sum(x*int(y) for x,y in zip(z,row))==0 for row in A.T)
    complete=True
    for K,(i,j) in enumerate(J.tolist()):
        if monotonic()-start>budget:
            complete=False
            break
        if i>j or (i,j)>tuple(sorted((rev[i],rev[j]))): continue
        side=base+b*(dist[J[:,0],i]+dist[J[:,1],j])
        order=np.argsort(-side)
        mid=b*int(base[K])
        for h,U in enumerate(order):
            first=mid+int(side[U])
            if b==1:
                if first<=best: break
                consider((U,K),first)
            else:
                if first+int(side[U])<=best: break
                for V in order[h:]:
                    score=first+int(side[V])
                    if score<=best: break
                    consider((U,K,V),score)
            if monotonic()-start>budget:
                complete=False
                break
        if not complete: break
    print(dict(n=n,block_sizes=(m,1,b),complete=complete,LP_profiles=checked,
               best_cut=best,symmetric_cut=symmetric,q=winner),flush=True)
    if winner is not None:
        print("lift",family(winner,b,m%2),flush=True)

for n in (5,7,9,11):
    for b in (2,1):
        search(n,b,22)
```
