```python
import sympy as sp
from functools import lru_cache
from itertools import combinations
from math import comb

x = sp.Symbol("x")

def subsets(items):
    items = tuple(items)
    for k in range(len(items) + 1):
        yield from combinations(items, k)

def stable(S):
    return all(b-a > 1 for a,b in zip(S,S[1:]))

def beta_from_alpha(alpha, U):
    return sum((-1)**(len(U)-len(T))*alpha[T] for T in subsets(U))

def dual_gamma(alpha, r, augmented=False):
    g = [0]*((r if augmented else r-1)//2+1)
    for S in subsets(range(1, r if augmented else r-1)):
        if stable(S):
            U = tuple(i for i in range(1,r) if i not in S)
            g[len(S)] += beta_from_alpha(alpha,U)
    return g

def from_gamma(g, degree):
    return sp.Poly(sp.expand(sum(a*x**i*(1+x)**(degree-2*i)
                                 for i,a in enumerate(g))),x)

def projective_alpha_factory(q):
    @lru_cache(None)
    def gaussian(d,a):
        if not 0 <= a <= d:
            return 0
        z = 1
        for i in range(a):
            z = z*(q**(d-i)-1)//1
        for i in range(a):
            z //= q**(a-i)-1
        return z

    @lru_cache(None)
    def alpha(d,n,S):
        if not S:
            return 1
        s = S[-1]
        return sum(gaussian(d,a)*comb(n,s-a)*alpha(a,s-a,S[:-1])
                   for a in range(max(0,s-n),min(d,s)+1))
    return alpha

def C_alpha(q,N):
    A = projective_alpha_factory(q)
    c = q**6*comb(N,4)
    out = {}
    for S in subsets(range(1,7)):
        out[S] = A(6,N,S)
        if 6 in S:
            T = S[:-1]
            out[S] += c*(A(3,4,T)-A(3,4,S))
    return out

print("Projective coalescence family C(q,q^3), rank 7:")
for q in (2,3,4,8,16,32,64,128,512):
    a = C_alpha(q,q**3)
    g = dual_gamma(a,7)
    p = from_gamma(g,6)
    coeff = list(reversed(p.all_coeffs()))
    defects = [coeff[i]**2-coeff[i-1]*coeff[i+1] for i in range(1,6)]
    disc = sp.discriminant(sum(v*x**i for i,v in enumerate(g)),x)
    print("q =",q, "gamma signs =",[sp.sign(v) for v in g],
          "log-concavity =",all(v>=0 for v in defects),
          "gamma discriminant sign =",sp.sign(disc))
    if disc < 0:
        print("COUNTEREXAMPLE gamma =",g)
        print("polynomial =",p.as_expr())
        print("discriminant =",disc)
        break

def affine_alpha(q):
    m=(q*q+1)//2
    N1=q**4
    N2=q**3*(q**3+q*q+q+1)
    N3=q*q*(q*q+1)*(q*q+q+1)
    triples=N1*comb(m,2)+comb(m,3)
    return {
        ():1,
        (1,):N1+m,
        (2,):N2+N1*m+comb(m,2),
        (3,):N3+triples,
        (1,2):q*N2+2*N1*m+2*comb(m,2),
        (1,3):q*q*N3+m*q*q*(q*q+1)+3*triples,
        (2,3):(q*q+q)*N3+m*q**4*(q*q+1)+3*triples,
        (1,2,3):q*(q*q+q)*N3+2*m*q**4*(q*q+1)+6*triples
    }

print("\nSigned negative zeta evaluations for rank-4 affine matroids:")
for q in (3,47,97,1009):
    a=affine_alpha(q)
    c=[sum(v for S,v in a.items() if len(S)==k) for k in range(4)]
    W=[sum((-1)**(k+1)*c[k]*comb(j+k,k+1) for k in range(4))
       for j in range(1,7)]
    print(q, "W =",W, "defect signs =",
          [sp.sign(W[i]**2-W[i-1]*W[i+1]) for i in range(1,5)])
```

