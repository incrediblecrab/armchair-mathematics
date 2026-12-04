```python
import math
import mpmath as mp
import sympy as sp

# Certify a lower bound for |zeta| on whole rectangles, not just on mesh points.
# All complex arithmetic, including log and exp, uses outward-rounded intervals.
I = mp.iv
I.dps = 155
R, C = I.mpf, I.mpc
N, X, K = 64, 256, 100
half = R(1)/2
def poly(a, w):
    v = a[-1]
    for b in reversed(a[:-1]):
        v = v*w + b
    return v

# Coordinates relative to pc=2+i(T+1/2) do not depend on T.
v = [C(0, R(j)/N-half) for j in range(N)]
u = [a/(3+a) for a in v]
D = [C(1)]
for a in u:
    D = [b-a.conjugate()*c for b,c in zip(D+[0], [0]+D)]
Du = [poly(D, a) for a in u]
invsep = [[1/(u[j+k]-u[j]) for j in range(N-k)] for k in range(1,N)]
q = R(4)/5  # sqrt(41/65) < 4/5
tail = 4*q**N/(1-q)
def slope(a):
    return sum(k*abs(b)*q**(k-1) for k,b in enumerate(a) if k)
LD = slope(D)

# Euler--Maclaurin: |R_K| <= 2*zeta(2K)/(2*pi)^(2K)
#   * |(p)_(2K)| * X^(1-Re(p)-2K)/(Re(p)+2K-1).
# Re(p)=2, |p+l|<384 (0<=l<200), 2*pi>6. Thus |R_K|<10^-123.
assert 4 * 10**123 < X * (2*K+1) * 4**(2*K)
err = R([-1,1])/10**123
em = []
for k in range(1,K+1):
    b = sp.bernoulli(2*k)/math.factorial(2*k)
    em.append(R(int(b.p))/int(b.q))
ln = [I.log(R(n)) for n in range(1,X+1)]
step = [I.exp(C(0,-a/N)) for a in ln]
def numerator(T):
    I.dps = 155
    terms = [I.exp(C(0,-T*a))/(n*n) for n,a in enumerate(ln,1)]
    vals = []
    for j in range(N):
        p = C(2,R(T)+R(j)/N)
        corr = em[-1]
        for k in range(K-1,0,-1):
            corr = em[k-1] + ((p+2*k-1)*(p+2*k)/(X*X))*corr
        z = sum(terms[:-1])+terms[-1]*(X/(p-1)+half+p*corr/X)+C(err,err)
        vals.append(Du[j]*(p-1)*z/(p*p))
        if j+1 < N:
            terms = [a*b for a,b in zip(terms,step)]
    dd = [vals[0]]
    for row in invsep:
        vals = [(b-a)*t for a,b,t in zip(vals,vals[1:],row)]
        dd.append(vals[0])
    P = [dd[-1]]
    for j in reversed(range(N-1)):
        P = [a-u[j]*b for a,b in zip([0]+P,P+[0])]
        P[0] += dd[j]
    return P

# For exact samples R=P/D. Cauchy residues applied to f(z)/(B(z)(z-w))
# give |f(w)-R(w)| <= 4 |B(w)|/(1-|w|) <= tail.
# Euler--Maclaurin input intervals enclose the *exact* P throughout.
def certify(T, P):
    I.dps = 35
    LP = slope(P)
    todo = [(R(3)/4,R(7)/8,R(0),R(1),0)]
    visits = leaves = depth = 0
    while todo:
        a,b,c,d,k = todo.pop()
        visits += 1
        x,y = (a+b)/2,(c+d)/2
        w = C(x-2,y-half)/C(x+1,y-half)
        # |w(s)-w(center)| <= (48/49)|s-center| < h.
        h = (b-a+d-c)/2
        # Both endpoints of the w-segment are in |w|<=q, a convex disk.
        plo = abs(poly(P,w))-LP*h
        dhi = abs(poly(D,w))+LD*h
        # Re(s)>1/2 implies |s^2/(s-1)| >= |s| >= T.
        if plo > dhi*(tail+1/(R(5)*T)):
            leaves += 1
            depth = max(depth,k)
        elif k >= 18 or visits > 4096:
            return False, leaves, k
        elif b-a > d-c:
            todo.extend([(a,x,c,d,k+1),(x,b,c,d,k+1)])
        else:
            todo.extend([(a,b,c,y,k+1),(a,b,y,d,k+1)])
    return True, leaves, depth

results = {}
for T in [111,102]+[j for j in range(100,129) if j not in (111,102)]:
    results[T] = certify(T,numerator(T))
    if T in (111,102) or not results[T][0]:
        print("T, certified |zeta|>1/5, leaves, max depth:", T, results[T], flush=True)
print("certified T:", sorted(t for t,r in results.items() if r[0]))
print("total certified leaves:", sum(r[1] for r in results.values() if r[0]))
```
