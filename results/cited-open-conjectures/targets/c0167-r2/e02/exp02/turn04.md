```python
from sympy.polys.rings import ring
from sympy import ZZ

P, u, v, w, z = ring("u,v,w,z", ZZ)

# Can a single edge-count certificate replace the low/high-t split?
# Write s=|U triangle V|, c=|U intersect V|, p=k-1, h=s+2c.
# The odd shifted eigenvalue is at most X=k+d, d(K+d)=ts.
# Since t>=1 and s<=K+1, d>=s/(K+1). Set d=s*N/D,
# D=K+1, N=1+z; all admissible tuples have z>=0.
# It suffices to prove y=m/X >= lambda1. The even Perron equation is
# (y-p)[(y+1)(y-j)-t*(s+4c)]-t*h^2=0, j=hub internal degree.
def summary(f):
    neg = [(mon, int(a)) for mon, a in f.items() if a < 0]
    return (len(f), len(neg), sorted(neg, key=lambda a: (sum(a[0]), a[0]))[:2])

for clique in (0, 1):
    for shared in (False, True):
        s = u+(1 if shared else 3)
        c = v+1 if shared else P.zero
        k = s+c+w
        p, h, ns = k-1, s+2*c, s+4*c
        K = k-(1-clique)
        D, N = K+1, 1+z
        T, X = K*D+s*N, k*D+s*N  # D*(K+d), D*(k+d)
        Q = N*T                    # t*D^2
        C = D**2 if clique else P.one
        J = 2*Q-C if clique else P.zero   # j*C
        L = k*p*D**2*C+Q*(2*h*C+J)       # m*D^2*C
        Y = D*C*X                         # y = L/Y
        B = T*(2*h*C+J)-p*s*D*C
        assert L-p*Y == N*B
        E = (L+Y)*(L-J*D*X)-Q*ns*(C*X)**2
        F = B*E-T*h**2*(C*X)**2*Y        # even Perron polynomial at y, times Y^3/N
        print("clique, shared:", clique, shared,
              "B terms/negative/examples:", summary(B),
              "F terms/negative/examples:", summary(F), flush=True)

# Exact near-equality trend for a=k,b=1,c=1,t=1. Here d_i=k or k+1,
# H=k+1+clique, so the degree-deficit identity gives R=k+1-O(k^-2).
# To locate the odd root, evaluate its cubic at x=k+1-A/k.
from sympy import symbols, expand, Poly
k, A = symbols("k A")
for clique in (0, 1):
    x = k+1-A/k
    f = (x-k)*(x*(x-(1-clique))-(k-1))-(k-1)**2
    print("clique", clique, "coefficients of k^3*f(k+1-A/k), descending:",
          Poly(expand(k**3*f), k).all_coeffs())
```
