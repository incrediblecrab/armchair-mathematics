```python
from math import comb, isqrt
from fractions import Fraction as F
from collections import Counter
from sympy import Matrix

# Large block has weight 1, small block has weight t. For a strict hit,
# every supported (small level i, large level j) satisfies j+i*t^2 < G(t)^2,
# where G(t)=E|S_q+t*S_p|. Bound the large degree of the top small-block mode.
def degree_cap(p,q,i):
    data=[(q-2*k,p-2*l,comb(q,k)*comb(p,l))
          for k in range(q+1) for l in range(p+1)]
    cuts=sorted({F(0)}|{-F(s,u) for s,u,w in data if u and s*u<0})
    N=2**(p+q)
    best=F(0)
    for x,y in zip(cuts,cuts[1:]+[cuts[-1]+2]):
        t=(x+y)/2
        a=sum(w*s*(1 if s+t*u>=0 else -1) for s,u,w in data)
        b=sum(w*u*(1 if s+t*u>=0 else -1) for s,u,w in data)
        assert a>=0 and b>=0
        if b*b>=i*N*N:
            if b*b>i*N*N or a:
                return q
        else:
            best=max(best,F(a*a*i,i*N*N-b*b))
    return min(q,(best.numerator-1)//best.denominator)

# Enumerate all integer-valued polynomials on 0,...,q of degree <= d inside
# [-R,R].  Integer Newton coefficients generate the full lattice. LLL only
# changes its basis; exact rational Gram-Schmidt sphere enumeration certifies
# completeness. The constant direction can be removed before enumeration.
def narrow_polys(q,d,R,nodecap=100000):
    n=q+1
    # Project orthogonally to constants and multiply all coordinates by n.
    rows=[]
    for j in range(1,d+1):
        v=[comb(k,j) for k in range(n)]
        rows.append([n*x-sum(v) for x in v])
    if not rows:
        return [tuple([c]*n) for c in range(-R,R+1)],0
    M,U=Matrix(rows).lll_transform()
    assert U*Matrix(rows)==M and abs(U.det())==1
    B=[[int(v) for v in M.row(i)] for i in range(d)]
    orth=[]; norm=[]; mu=[[F(0)]*d for _ in range(d)]
    for i,b in enumerate(B):
        v=list(map(F,b))
        for j in range(i):
            mu[i][j]=sum(x*y for x,y in zip(b,orth[j]))/norm[j]
            v=[x-mu[i][j]*y for x,y in zip(v,orth[j])]
        orth.append(v); norm.append(sum(x*x for x in v))
    coef=[0]*d; out=[]; nodes=0
    def visit(i,left):
        nonlocal nodes
        nodes+=1
        if nodes>nodecap:
            raise TimeoutError
        if i<0:
            w=[sum(k*b[j] for k,b in zip(coef,B)) for j in range(n)]
            assert all((x-w[0])%n==0 for x in w)
            h=[(x-w[0])//n for x in w]
            for c in range(-R-min(h),R-max(h)+1):
                out.append(tuple(x+c for x in h))
            return
        c=-sum((coef[k]*mu[k][i] for k in range(i+1,d)),F(0))
        v=left/norm[i]
        s=isqrt(v.numerator*c.denominator**2//v.denominator)
        for k in range(-((s-c.numerator)//c.denominator),
                       (s+c.numerator)//c.denominator+1):
            coef[i]=k
            visit(i-1,left-(k-c)**2*norm[i])
    try:
        visit(d-1,F(n**3*R**2))
    except TimeoutError:
        return None,nodes
    return out,nodes

for p in (2,3,4):
    for q in range(max(p,12-p),25-p):
        d=degree_cap(p,q,p)
        # top finite difference of 0/1 rows is in [-2^(p-1),2^(p-1)].
        vs,nodes=narrow_polys(q,d,2**(p-1),10000)
        if vs is None:
            print((p,q,d),"sphere budget",nodes,flush=True)
        else:
            counts=Counter(max(v)-min(v) for v in vs)
            print((p,q,d),"top-mode ranges:",sorted(counts.items()),
                  "nodes",nodes,flush=True)
```
