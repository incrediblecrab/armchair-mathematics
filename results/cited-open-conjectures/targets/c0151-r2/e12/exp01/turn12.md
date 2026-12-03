```python
import os
for name in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[name] = "1"

from itertools import combinations
from fractions import Fraction as Q
from collections import Counter
import math
import numpy as np
from scipy.optimize import linprog
import sympy as sp

hs = """
1b5bdbbfbfd3f1 1b7acfbfb7d7f4 1bbdf3bfb7cff8 1bdadfbfafd7f0 1bdbf7e6ef73cc 1bfedfbfa7c7f0 1dbcbfe77fbbf0 1dfce75fdfeaf8 1f7cdfbfcfb3f0 1fbbeb9d7fabe8 1fd7dfafafd3f0 2bdbd7abff9bf0 357bf3bfafd7f8 3779d79fdfebf8 377bdfaf9f67d5 377bdfafafd3f0 3797dfa7bfdbf4 3dfe76dedf5ff0 3ed3dfbfafd3f0 3f995ebfbfdbf0 3fdb5ebfafd3f0 3fdbd7aa7d9ff0 5af6dfbfafd7f0 5af7f7e7afd73c 5b6ff37fafd7b8 5fc7bf3fafd3f0 66febb6f7fbbf0 66fff2eedfafb8 6fcf7eeedf63d1 72b7def6df4fd8 7677db7f77cbd8 767adeff6fd3f0 767bbb7f5fb3f0 767bbb7f779bf0 775b7afef71ff0 776b9fbfb7d3f0 777b1fbfb7d3f0 77b7addedf1ff0 7b8d76feffd3f0 7baf7e6f5fabf0 7baf7e775f9bf0 7cd57ef6ff9bf0 7ce7bf6f6fb3f0 7ce7bf776fb3e8 7cf67efe9f67f0 7cf67efee767cc 7cf73f776fb3e8 7d4d7ef6ffabe8 7d6e7efeaf57f0 7d6e7efeaf67e8 7d6f7eeed767d4
1bbdebdfb7cff8 1bbdf7d7dfdbf0 1bbdf7efd7e3f0 1bbdf7efe7e3f0 1bbeefd7dfdbf0 1bbefbcfefebb8 1bfed79fdfdbf0 1f79efdfd7e3f0 1f7cdfbf9fe3f0 1f7dcfdfd7e3f0 1fd7dfaf9fe3f0 357be7d7dfdbf8 377bdfaf57afd6 377bdfaf9fe3f0 3797df8fdfebf4 37b3efdfd7e3f0 3cd5dfcfefebf8 3cf7d79fdfdbf0 3cfabfcfefebb8 3cfe9f9fdfdbf0 3eb5dfbf9fe3f0 3fbd5ebf9fe3f0 5a7befd7dfdbf0 5a7bfbcfefebb8 5a7edfb7dfdbf0 5a7efb6fefebb8 5af6f3f7f7f33c 5af6f76fefebb8 5fc7bf3f9fe3f0 767abf7f5fe3f0 77587efeffe3f0 7763dfbfb7e3f0
""".split()
assert len(set(hs))==len(hs)==83
n=11; full=(1<<n)-1; pairs=list(combinations(range(n),2))
def adj(h):
    A=np.zeros((n,n),np.int64)
    for k,(i,j) in enumerate(pairs): A[i,j]=A[j,i]=(int(h,16)>>k)&1
    return A
def bits(b):
    return [i for i in range(n) if b>>i&1]
def faces(A):
    a=[sum(1<<int(j) for j in np.flatnonzero(row)) for row in A]
    # The complements of the four independent parts must form a partition
    # of nonadjacency into four equivalence classes on the support.
    valid={}
    for s in range(1,full+1):
        if s.bit_count()<4:continue
        groups={s&~a[i] for i in bits(s)}
        if len(groups)==4 and sum(g.bit_count() for g in groups)==s.bit_count():
            valid[s]=sorted(groups)
    return [(s,p) for s,p in valid.items()
            if all((s|1<<j) not in valid for j in bits(full^s))]

def face_lp(A,parts):
    u=sum((bits(g) for g in parts),[])
    eq=np.array([[(g>>i)&1 for i in u]+[0] for g in parts])
    res=linprog([0]*len(u)+[-1],A_ub=np.c_[-A[:,u],np.ones(n)],
                b_ub=np.zeros(n),A_eq=eq,b_eq=[.25]*4,bounds=(0,None),method="highs")
    assert res.success
    y=[Q(0)]*n
    for i,z in zip(u,res.x[:-1]):y[i]=Q(float(z)).limit_denominator(10**5)
    alpha=[Q(float(-z)).limit_denominator(10**5) for z in res.ineqlin.marginals]
    assert min(y)>=0 and min(alpha)>=0 and sum(alpha)==1
    assert all(sum(y[i] for i in bits(g))==Q(1,4) for g in parts)
    d=[sum(y[j] for j in range(n) if A[i,j]) for i in range(n)]
    z=[sum(alpha[i] for i in range(n) if A[i,j]) for j in range(n)]
    ub=sum(max(z[i] for i in bits(g)) for g in parts)/4
    assert ub==min(d) and ub<=Q(5,8)
    return ub,y

# At a violating maximizer let a_i=(E_ij sqrt(x_j))_j. Then
# F=a_i' 1_(0,infty)(B) a_i. On [-1/2,3/4] the polynomial
# p(t)=(1+3t-4t²)^2 majorizes this projector, and at 3/4,-1/4,0
# its values are 1,0,1. Evaluate its diagonal bound without radicals.
def rows(A,w):
    N=sum(w)
    U=sp.Matrix(A.tolist()); D=sp.diag(*map(int,w)); L=U*D
    H=N*N*U+3*N*L*U-4*L*L*U
    return [Q(sum(int(w[j])*int(H[i,j])**2 for j in range(n)),N**5)
            for i in range(n)]
def integers(y):
    d=math.lcm(*(z.denominator for z in y))
    return [int(z*d) for z in y]

hist=Counter(); facehist=Counter(); picked=None; totalfaces=touch=0; rowmax=Q(0)
for h in hs:
    A=adj(h); F=faces(A);scores=[]
    assert F
    for s,parts in F:
        t,y=face_lp(A,parts); scores.append(t)
        facehist[t]+=1;totalfaces+=1
        if t>=Q(9,16):touch+=1
        # Independently check the polynomial against the exact closed form
        # at a balanced four-partite distribution. Zero-weight types are
        # retained, which matters for stationary sequences approaching it.
        w=integers(y);N=sum(w)
        b=np.array(w);deg=A@b
        per=np.array([A@(b*np.array([(g>>i)&1 for i in range(n)])) for g in parts])
        value=[Q(int(deg[i]),N)+Q(int(deg[i])**2-4*sum(int(p[i])**2 for p in per),N*N)
               for i in range(n)]
        i=int(np.argmin(deg))
        assert np.count_nonzero(per[:,i])<=3
        assert value[i]<=t-t*t/3<=Q(95,192)
        rowmax=max(rowmax,value[i])
        if t>=Q(9,16) and (picked is None or t>picked[0]):
            assert rows(A,w)==value
            picked=t,h,parts,w,i,value[i]
    hist[max(scores)]+=1
print("maximal balanced four-partite faces",totalfaces,
      "faces meeting the closed clip",touch,
      "exact face max-min-degree histogram",{str(k):v for k,v in sorted(facehist.items())})
print("template optimum histogram",{str(k):v for k,v in sorted(hist.items())},
      "templates with some balanced face in closed clip",sum(v for k,v in hist.items() if k>=Q(9,16)))
print("largest computed polynomial value at a min-degree type among the face LP representatives",
      rowmax,"theoretical ceiling",Q(95,192),"representative",picked,flush=True)

# For ANY balanced induced complete 4-partite distribution y on a
# non-4-colorable K5-free actual template, some i has degree <=5/8.
# Otherwise label each type by a missed part; two adjacent types missing
# the same part must have disjoint neighborhoods in another part, hence
# d_i+d_j<=5/4. At y the row majorant for this i is <=95/192.
# The kth moment a_i' B^k a_i is a [0,1]-valued test of k+1 iid draws.
# Thus its change is <= (k+1)*TV. This gives an explicit excluded tube.
lip=sum(abs(c)*(k+1) for k,c in enumerate([1,6,1,-24,16]))
radius=(Q(9,16)-Q(95,192))/lip
print("uniform TV exclusion radius around each actual balanced face",radius,"Lipschitz constant",lip)

h="3eb5dfbf9fe3f0";A=adj(h)
w=[937493,937493,624983,20,20,20,20,2499973,2499973,1250003,1250002]
b=[3,3,2,0,0,0,0,8,8,4,4];N=sum(w)
tv=sum(abs(Q(wi,N)-Q(bi,32)) for wi,bi in zip(w,b))/2
assert tv<radius
rr=rows(A,w);i=min(range(n),key=rr.__getitem__)
print("close strict witness",h,"TV",tv,"excluded as violating maximizer at type",i,
      "exact polynomial bound",rr[i],"outward upper /10^12",math.ceil(rr[i]*10**12),
      "clip numerator",min(16*(N-w[j])*int(A[j]@w)-9*N*N for j in range(n)))
# Exhibit arbitrarily large integer parameters approaching equality from
# inside the strict clip. The positive endpoint and the weak endpoint can
# be mixed because d_i > 9/(16(1-x_i)) is a strict convex epigraph.
# Use small integer offsets if available; certify all k by coefficients.
ok=[]
for c in range(1,7):
    for a0 in range(-4,3):
        for a1 in range(-4,3):
            for a2 in range(-4,3):
                for a3 in range(-4,3):
                    a4=-(2*a0+a1+4*c+2*a2+2*a3)
                    v=[a0,a0,a1,c,c,c,c,a2,a2,a3,a3+a4]
                    if max(abs(j) for j in v)>8:continue
                    bb=np.array(b);vv=np.array(v)
                    # w(k)=k*b+v and sum(w(k))=32k.
                    assert vv.sum()==0
                    d0=A@bb;dv=A@vv
                    c2=16*(32-bb)*d0-9*32**2
                    c1=16*((32-bb)*dv-vv*d0);c0=-16*vv*dv
                    # Shift k=s+16: nonnegative polynomial coefficients
                    # with positive constant certify the full half-line.
                    if min(16*bb+vv)<=0 or min(c2)<0 or min(32*c2+c1)<0 or min(256*c2+16*c1+c0)<=0:continue
                    ok.append((sum(abs(i) for i in v),tuple(v)))
assert ok
_,v=min(ok);k=sp.symbols("k",positive=True,integer=True)
wk=[k*z+t for z,t in zip(b,v)]
qpoly=(sp.Matrix(A.tolist())*sp.diag(*wk)).charpoly().as_expr()
print("strict family w(k)=k*b+v, all k>=16:",h,"b",b,"v",v,"n=32k",
      "TV from balanced limit",Q(sum(abs(j) for j in v),64),"/k")
print("quotient polynomial factored:",sp.factor(qpoly))
```
