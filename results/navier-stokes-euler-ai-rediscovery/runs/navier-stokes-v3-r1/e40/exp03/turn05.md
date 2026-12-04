```python
import sympy as S

# Compare the full flow with the flow Galerkin-truncated at N=n+1,
# starting with the same small multiple of the two-mode datum.
n, L, nu = S.symbols("n L nu", positive=True)
s = S.symbols("s", nonnegative=True)
beta = S.sqrt(n*n+1)
p, q = (n,0,0), (n,1,0)
def neg(j): return tuple(-x for x in j)
def add(j,k): return tuple(x+y for x,y in zip(j,k))
V = S.Matrix
zero = V([0,0,0])
w = {p:V([0,n,-S.I*L])/2, q:V([-1,n,-S.I*L])/2}
w.update({neg(j):u.conjugate() for j,u in list(w.items())})
def adv(u,v):
    out = {}
    for j,U in u.items():
        for k,W in v.items():
            r = add(j,k)
            out[r] = out.get(r,zero) + S.I*U.dot(V(k))*W
    return out
r = add(p,q)
B = adv(w,w)[r]
zplus = (-B + V(r)*V(r).dot(B)/V(r).dot(V(r))).applyfunc(S.factor)
z = {r:zplus, neg(r):zplus.conjugate()}
wz, zw = adv(w,z), adv(z,w)
def transfer(j):
    return S.factor(-sum(w[k].dot(wz.get(neg(k),zero)+zw.get(neg(k),zero))
                         for k in (j,neg(j))))
P, Q = transfer(p), transfer(q)
K = n*n/(8*(4*n*n+1))
assert S.simplify(P-K*(3*n*n-L*L)) == 0
assert S.simplify(Q-K*(L*L-3*n*n-1)) == 0
assert S.simplify(P+Q+K) == 0
print("unweighted modal transfers divided by K:", S.factor(P/K), S.factor(Q/K))

# A=e^{-alpha*t}, H'=A-delta*H, H(0)=0. The Laplace transform
# of A*H is the positive factor 1/[(s+2alpha)(s+alpha+delta)].
alpha, delta = nu*(2*n*n+1), nu*(4*n*n+1)
mass = S.factor((1/(s+2*alpha)-1/(s+alpha+delta))/(delta-alpha))
assert S.simplify(mass*(s+2*alpha)*(s+alpha+delta)-1) == 0

# At order epsilon^4, the difference of resolved half-H^{1/2}
# energies is obtained by propagating the two transfers to the endpoint.
# Each paired mode has TWO equal heat factors, one from the test mode.
Dhat = mass*(n*P/(s+2*nu*n*n) + beta*Q/(s+2*nu*beta**2))
numer = S.factor(Dhat/mass*(s+2*nu*n*n)*(s+2*nu*beta**2))
assert S.simplify(numer - (s*(n*P+beta*Q)+2*nu*n*beta*(beta*P+n*Q))) == 0
assert S.simplify(Dhat.subs(s,0)/mass.subs(s,0) - (P/n+Q/beta)/(2*nu)) == 0

# Example n=nu=1, L=3: the leading discounted storage difference
# changes sign at an explicit positive discount, although the leading
# instantaneous discarded-mode feedback is positive for every t>0.
ex = {n:1, L:3, nu:1}
sstar = S.radsimp(S.solve(numer.subs(ex),s)[0]).expand()
assert sstar.is_positive
print("n=nu=1,L=3: Laplace numerator divided by K =", S.expand((numer/K).subs(ex)))
print("sign-change discount =", sstar)
print("undiscounted integrated feedback coefficient =", S.simplify(((n*P+beta*Q)*mass).subs(ex).subs(s,0)))
print("undiscounted integrated stored-energy difference coefficient =", S.simplify(Dhat.subs(ex).subs(s,0)))
```
