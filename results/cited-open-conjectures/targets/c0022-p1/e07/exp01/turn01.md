```python
from fractions import Fraction as F
from itertools import accumulate
import sympy as sp

# An exact Q-order test: the support of Schur multiplication by the
# theta_1 projector, with loops removed, must be a path starting at E_0.
def audit(b, c, eigen):
    d, k = len(b), b[0]
    b, c = list(b) + [0], [0] + list(c)
    assert len(eigen) == d+1 and eigen[0] == k
    assert all(x > y for x, y in zip(eigen, eigen[1:]))
    shells = [1]
    for i in range(d):
        h, rem = divmod(shells[-1]*b[i], c[i+1])
        assert rem == 0
        shells.append(h)
    U = []
    for x in eigen:
        v = [F(1), F(x,k)]
        for i in range(1,d):
            v.append(((x-k+b[i]+c[i])*v[i] - c[i]*v[i-1])/b[i])
        assert (x-k+c[d])*v[d] == c[d]*v[d-1]
        U.append(v)
    # Positive diagonal scalings do not change the path or its ordering.
    adj = [set() for _ in U]
    for j in range(d+1):
        for h in range(j+1,d+1):
            v = sum(w*a*z*y for w,a,z,y in zip(shells,U[1],U[j],U[h]))
            assert v >= 0
            if v:
                adj[j].add(h)
                adj[h].add(j)
    order = [0]
    while len(order) <= d:
        nxt = adj[order[-1]] - set(order[:-1])
        if len(nxt) != 1:
            break
        order.append(nxt.pop())
    isQ = len(order) == d+1 and sum(map(len,adj)) == 2*d
    u = U[1]
    g = [(x-y)/(1-u[1]) for x,y in zip(u,u[1:])]
    S = list(accumulate(g))
    R = [F(i*i)/s for i,s in enumerate(S,1)]
    ratios = {(g[i]+g[i+2])/g[i+1] for i in range(d-2)}
    beta = ratios.pop() if len(ratios) == 1 else None
    if isQ:
        assert order[1] == 1 and beta is not None
    return (tuple(order) if isQ else None), beta, g, R

# g_i = p_{i-1} t - p_{i-2}, p_{-1}=-1, p_0=0, p_1=1.
# At n=d-2 the strict failure condition is A*t>B.
def threshold(d, beta):
    n = d-2
    p = {-1:F(-1), 0:F(0), 1:F(1)}
    for j in range(2,n+1):
        p[j] = beta*p[j-1]-p[j-2]
    A = n*n*p[n] - (2*n+1)*sum(p[j] for j in range(n))
    B = n*n*p[n-1] - (2*n+1)*sum(p[j-1] for j in range(n))
    assert A > 0
    return A,B,B/A

print("Bipartite doubles of non-pentagon known primitive triangle-free SRGs:")
for name,k,mu,minus_s in [
    ("Petersen",3,1,2), ("Clebsch",5,2,3), ("Hoffman-Singleton",7,1,3),
    ("Gewirtz",10,2,4), ("M22",16,4,6), ("Higman-Sims",22,6,8)]:
    r = minus_s-mu
    order,beta,g,R = audit([k,k-1,k-mu,mu,1], [1,mu,k-mu,k-1,k],
                            [k,minus_s,r,-r,-minus_s,-k])
    print(name, "Q-order:",order, "beta:",beta, "g2:",str(g[1]))
    if order and beta > 2:
        print("  g:",list(map(str,g)), "R3,R4,R5:",list(map(str,R[-3:])),
              "A,B,B/A:",list(map(str,threshold(5,beta))))

print("Sylvester Hadamard controls (diameter four, genuine growing term):")
for m in (2,3,4,5):
    h = 2**m
    k = h*h
    order,beta,g,R = audit([k,k-1,k//2,1],[1,k//2,k-1,k],[k,h,0,-h,-k])
    print("k",k,"order",order,"beta",beta,"g2",g[1],"argmax",R.index(max(R))+1)

print("Symplectic dual polar graphs C_d(q), actual Schur paths checked:")
cases = 0
for q in (2,3,4,5):
    J = lambda i: (q**i-1)//(q-1)
    for d in (5,6,7,8,10,12):
        order,beta,g,R = audit([q**(i+1)*J(d-i) for i in range(d)],
                                [J(i) for i in range(1,d+1)],
                                [q*J(d-i)-J(i) for i in range(d+1)])
        A,B,T = threshold(d,beta)
        assert order == tuple(range(d+1)) and beta == q+F(1,q)
        assert g[1] == F(1,q) < T and all(x<y for x,y in zip(R,R[1:]))
        cases += 1
print(cases,"passed")

# For an antipodal double with this Leonard recurrence the gaps are
# reflection-symmetric, hence proportional to q^(i-1)+q^(d-i).
# Isolate every sign region continuously in q>1, not just integer bases.
q = sp.symbols("q")
for d in range(5,16):
    n = d-2
    H = [q**i+q**(d-1-i) for i in range(d)]
    P = sp.Poly(n*n*H[n]-(2*n+1)*sum(H[:n]),q)
    roots = [(a,b,m) for (a,b),m in P.intervals(inf=1,eps=sp.Rational(1,10000))]
    assert P.eval(1) < 0
    print("symmetric d",d,"q>1 roots",roots,"unnormalized failure margin at q=2",P.eval(2))
```
