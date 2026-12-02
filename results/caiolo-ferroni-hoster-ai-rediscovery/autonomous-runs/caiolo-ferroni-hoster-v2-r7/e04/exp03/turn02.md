```python
from math import comb, factorial
from sympy import ZZ
from sympy.polys.rings import ring

# Try to certify all finite parameters, not just the sampled primes.
# Q=q-2, S=s-2, U=n-(s^2+s+1) are nonnegative for d>=3.
R,Q,S,U = ring("Q,S,U", ZZ)
s = S+2
n = s*s+s+1+U
D = s*(s+1)

def gamma(q,n,L,u):
    ga = [[1]]
    for m in range(1,10):
        p = ga[-1]
        ga.append([1]+[p[k-1]+q**k*p[k] for k in range(1,m)]+[1])
    subs = [[1],[1,1],[1,u,1],[1,n,L,1]]
    mult = [1,n,L,1]
    F,H = {},[0]*5
    for a in range(9):
        for b in range(min(3,8-a)+1):
            r = a+b
            v = [int(r==0)]+[0]*min(r,4)
            for i in range(a+1):
                for j in range(b+1):
                    k = r-i-j
                    if k:
                        w = (-1)**(k+1)*ga[a][i]*subs[b][j]
                        for e,c in enumerate(F[i,j]):
                            for h in range(e,min(len(v),e+k+1)):
                                v[h] += w*c
            F[a,b] = v
            k = 9-r
            w = (-1)**(k+1)*ga[9][a]*mult[b]
            for e,c in enumerate(v):
                for h in range(e,min(5,e+k)):
                    H[h] += w*c
    g = []
    for i in range(5):
        g.append(H[i]-sum(g[j]*comb(8-2*j,i-j) for j in range(i)))
    return g

def basis(q):
    z,p,l,pl = [gamma(q,*v) for v in
                [(0,0,0),(1,0,0),(0,1,0),(0,1,1)]]
    return [[z[i],p[i]-z[i],l[i]-z[i],pl[i]-l[i]] for i in range(5)]

# For every flag, the old geometry contributes a Gaussian multinomial
# of degree <= binom(9,2). Recover its polynomial in Q by differences.
table = [basis(2+j) for j in range(37)]
def interp(v):
    out,f = R.zero,R.one
    for j in range(37):
        c,rem = divmod(v[0],factorial(j))
        assert not rem
        out += c*f
        f *= Q-j
        v = [b-a for a,b in zip(v,v[1:])]
    return out

w = (D,D*n,n*(n-1),(s+1)*n*(n-1))
G = [sum(w[j]*interp([m[i][j] for m in table]) for j in range(4))
     for i in range(5)]
def ev(p,q,s0,n0):
    return sum(c*(q-2)**a*(s0-2)**b*(n0-s0*s0-s0-1)**h
               for (a,b,h),c in p.items())

for q,s0,d in [(2,2,3),(43,3,7),(79,8,4)]:
    n0 = (s0**d-1)//(s0-1)
    D0 = s0*(s0+1)
    assert [ev(p,q,s0,n0) for p in G] == [
        D0*c for c in gamma(q,n0,n0*(n0-1)//D0,s0+1)]

# Strict inequalities G_i^2 > 4 G_{i-1} G_{i+1} suffice for simple
# negative roots. A positive constant and nonnegative monomial
# coefficients would certify each inequality on the full orthant.
for name,p in ([(f"D*g{i}",g) for i,g in enumerate(G)] +
               [(f"K{i}",G[i]**2-4*G[i-1]*G[i+1]) for i in (1,2,3)]):
    neg = sorted(m for m,c in p.items() if c<0)
    print(name,"terms",len(p),"negative",len(neg),
          "constant",p.get((0,0,0),0),
          "degrees",tuple(max(m[j] for m in p) for j in range(3)))
    if neg:
        print("negative exponents by U degree:",
              {h:(min(a for a,b,k in neg if k==h),
                  max(a for a,b,k in neg if k==h),
                  min(b for a,b,k in neg if k==h),
                  max(b for a,b,k in neg if k==h))
               for h in sorted({m[2] for m in neg})})
        print("first negative monomials:",[(m,p[m]) for m in neg[:3]])
```
