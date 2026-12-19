```python
from fractions import Fraction as F
from itertools import product, permutations, combinations
from functools import cache
from math import comb, factorial

# Rank 3: bound collision derivatives after grouping *within each total
# shift*. For a fixed orbit of d, the weights prod beta[N_i,d_i](1)
# increase under a swap that moves a larger shift to a larger N_i (TP2).
# The layer-cake decomposition of these weights uses only upper sets of
# this finite order. Test each upper set by polynomial arithmetic in the
# two nonnegative gaps g=N2-N1-1, h=N3-N2-1.
def jet_delta(d):
    # Sparse polynomial Delta(N+(1+e)d) in g,h,e.
    out={(0,0,0):1}
    for i,j in combinations(range(3),2):
        s=d[j]-d[i]
        terms=[((0,0,0),j-i+s),((0,0,1),s)]
        if i==0: terms.append(((1,0,0),1))
        if j==2: terms.append(((0,1,0),1))
        nxt={}
        for m,c in out.items():
            for n,v in terms:
                k=tuple(x+y for x,y in zip(m,n))
                nxt[k]=nxt.get(k,0)+c*v
        out=nxt
    return out

def upper_sets(ds):
    edges=[]
    for a,d in enumerate(ds):
        for i,j in combinations(range(3),2):
            if d[i]>d[j]:
                f=list(d)
                f[i],f[j]=f[j],f[i]
                edges.append((a,ds.index(tuple(f))))
    for bits in range(1,1<<len(ds)):
        if all(not(bits>>a&1) or bits>>b&1 for a,b in edges):
            yield [d for a,d in enumerate(ds) if bits>>a&1]

caps={}
for L in (1,2,3):
    K=4-L
    bounds=[F(0)]*(K+1)
    bad=[]
    count=0
    for part in sorted({tuple(sorted(d)) for d in product(range(L+1),repeat=3)
                        if sum(d)==L}):
        ds=sorted(set(permutations(part)))
        vd={d:jet_delta(d) for d in ds}
        for A in upper_sets(ds):
            count+=1
            for i,j in product(range(4),repeat=2):
                den=sum(vd[d].get((i,j,0),0) for d in A)
                for k in range(K+1):
                    num=sum(abs(vd[d].get((i,j,k),0)) for d in A)
                    if den<0 or (den==0 and num):
                        bad.append((part,A,(i,j,k),num,den))
                    elif den:
                        bounds[k]=max(bounds[k],F(num,den))
    print("L",L,"upper sets",count,"absolute Vandermonde Taylor caps",bounds,
          "uncertified coefficient comparisons",len(bad),"first",bad[:2])
    if not bad: caps[L]=bounds

# w[n,d](1) has a real-rooted generating polynomial (1+x)(n+x*d/dx)
# at each step. Log-concavity plus the recurrence implies TP2 in (n,d).
# As an independent exact check, cross-multiply rather than divide by zeros.
beta=[[0]*5,[1,0,0,0,0]]
for n in range(1,300):
    row=beta[-1]
    new=[(n+d)*row[d]+((n+d-1)*row[d-1] if d else 0) for d in range(5)]
    assert all(new[j]*row[i]>=new[i]*row[j] for i,j in combinations(range(5),2))
    beta.append(new)

@cache
def H(n):
    return sum((F(1,i) for i in range(1,n+1)),F(0))
def Q(M,L):
    return max(0,F(M+L,L+1)*(H(M+L)-H(2*L+1)))

if len(caps)==3:
    def cost(L,k,U):
        # Taylor coefficients of an individual path weight at p=1 are
        # at most its constant weight times (L*U)^a/a!.
        if k==0: return F(1)
        return sum(caps[L][h]*(L*U)**(k-h)/factorial(k-h)
                   for h in range(k+1))
    def margins(M):
        U=H(M)-1
        e3=Q(M,3)+3-cost(3,1,U)
        e2=e3*Q(M,2)+1-3*cost(2,1,U)-cost(2,2,U)
        e1=e2*Q(M,1)-F(5,2)-2*cost(1,1,U)-3*cost(1,2,U)-cost(1,3,U)
        return e3,e2,e1
    # Certify an infinite tail, not a sampled threshold. For M>=M0>=64,
    # Q(M,L)>=M0*U/(2*(L+1)). Check shifted polynomial coefficients at
    # U=3+z; H_64-1>3. The mixed correction is already strictly positive.
    from sympy import symbols, Poly, Rational
    z=symbols('z')
    U=z+3
    for M0 in range(64,2049):
        def q(L): return M0*U/(2*(L+1))
        e3=q(3)+3-cost(3,1,U)
        e2=e3*q(2)+1-3*cost(2,1,U)-cost(2,2,U)
        e1=e2*q(1)-Rational(5,2)-2*cost(1,1,U)-3*cost(1,2,U)-cost(1,3,U)
        if all(min(Poly(v,z).all_coeffs())>=0 for v in (e3,e2,e1)):
            break
    else: raise ArithmeticError("no infinite-tail certificate in search range")
    fail=[m for m in range(3,M0) if min(margins(m))<0]
    print("uniform rank-3 tail M >=",M0,"shifted margins",[Poly(v,z).as_expr() for v in (e3,e2,e1)])
    print("finite failing M intervals",[(m,k) for m in fail if m-1 not in fail
          for k in [next((u-1 for u in range(m,M0+1) if u not in fail),M0-1)]])
    if fail:
        top=max(fail)
        f=[]
        for n in range(top+2):
            v=[1,0,0,0,0]
            for i in range(1,n+1):
                a=n+1-i
                v=[a*v[k]+(i*v[k-1] if k else 0) for k in range(5)]
            f.append(v)
        def pair(n,m):
            return [sum(f[n-1][i]*f[m][k-i]-f[m-1][i]*f[n][k-i]
                        for i in range(k+1)) for k in range(5)]
        pairs={(n,m):pair(n,m) for n,m in combinations(range(1,top+1),2)}
        least=None
        count=negative=zero=0
        for m in fail:
            for n,k in combinations(range(1,m),2):
                if n+k+m<8: continue
                a,b,c=pairs[k,m],pairs[n,m],pairs[n,k]
                v=sum(f[n+1][i]*a[4-i]-f[k+1][i]*b[4-i]+f[m+1][i]*c[4-i]
                      for i in range(5))
                count+=1
                least=min(least or (v,n,k,m),(v,n,k,m))
                negative+=v<0
                zero+=v==0
                if v<=0:
                    print("FULL QUARTIC",v,"I=(0,1,2) J=",(n-1,k-1,m-1),"D=",n+k+m,flush=True)
        print("rank-3 direct finite certificate: count,negative,zero,minimum(c4,N)",
              count,negative,zero,least)
```
