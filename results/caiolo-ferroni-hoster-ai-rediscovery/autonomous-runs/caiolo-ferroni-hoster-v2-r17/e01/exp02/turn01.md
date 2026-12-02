```python
from functools import cache
from math import prod
import numpy as np

@cache
def flag_rows(r):
    full = (1 << (r-1)) - 1
    stable = [s for s in range(1 << (r-2)) if not (s & (s << 1))]
    rows = []
    for mask in range(full+1):
        ranks = tuple(j for j in range(1,r) if mask & (1 << (j-1)))
        w = [0]*((r-1)//2+1)
        for s in stable:
            if not (s & mask):
                w[s.bit_count()] += (-1)**((full ^ s ^ mask).bit_count())
        rows.append((ranks, tuple(w)))
    return rows

@cache
def G(q,n,k):
    if k < 0 or k > n: return 0
    if k == 0 or k == n: return 1
    return G(q,n-1,k-1) + q**k * G(q,n-1,k)

def direct(r,q,n,N):
    g = [0]*((r-1)//2+1)
    for J,w in flag_rows(r):
        f = N[J[0]]*prod(G(q,n-a,b-a) for a,b in zip(J,J[1:])) if J else 1
        for i,v in enumerate(w): g[i] += v*f
    return tuple(g)

def disc(g):
    g = list(g)
    while g and g[-1] == 0: g.pop()
    if len(g) < 3: return 1
    if len(g) == 3:
        a,b,c = g
        return b*b-4*a*c
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def cubic_form(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

@cache
def pencil_line(q):
    def at(m):
        N = {j:G(q,7,j)-m*G(q,6,j)+(m-1)*G(q,5,j) for j in range(1,7)}
        return direct(7,q,7,N)
    a,b = at(1),at(2)
    return a,tuple(y-x for x,y in zip(a,b))

def pencil(q,m):
    a,b = pencil_line(q)
    return tuple(x+(m-1)*y for x,y in zip(a,b))

# Multiply every rank-six flag count by D=q^10 * product_{i=1}^5(q^i-1).
# The scaled numerators for a nonempty J depend only on min J and max J.
@cache
def single_weights(q):
    Q = tuple(q**i for i in range(6))
    B = tuple(prod(Q[i]-1 for i in range(1,k+1)) for k in range(6))
    D = q**10 * B[5]
    W = {}
    for J,w in flag_rows(6)[1:]:
        j,k = J[0],J[-1]
        den = q**(k*(k-1)//2) * prod(B[b-a] for a,b in zip((0,)+J,J))
        scale,rem = divmod(D,den)
        assert not rem
        v = W.setdefault((j,k),[0,0,0])
        for i in range(3): v[i] += w[i]*scale
    return D,Q,W

def scaled_single(q,X,Y):
    D,Q,W = single_weights(q)
    g = [D*w for w in flag_rows(6)[0][1]]
    px,py = [1],[1]
    for i in range(5):
        px.append(px[-1]*(X-Q[i]))
        py.append(py[-1]*(Y-Q[i]))
    for (j,k),w in W.items():
        f = (px[j]-py[j])*prod(X-Q[i] for i in range(j,k))
        for i in range(3): g[i] += w[i]*f
    return tuple(g)

for q,n,d in [(2,6,1),(2,7,5),(3,7,6)]:
    N = {k:G(q,n,k)-G(q,d,k) for k in range(1,6)}
    g = direct(6,q,n,N)
    assert scaled_single(q,q**n,q**d) == tuple(single_weights(q)[0]*x for x in g)
    print("single sample", (q,n,d), "gamma",g,"disc",disc(g))
for q,m in [(3,1),(3,2),(5,4)]:
    g = pencil(q,m)
    print("pencil sample",(q,m),"gamma",g,"disc",disc(g))

# Tensor Newton coefficients: on nonnegative integers all binomial(t,k)>=0.
# Nonnegative coefficients and strictly positive constant certify positivity.
def certify(label,degrees,fn):
    shape = tuple(d+1 for d in degrees)
    A = np.empty(shape+(2,),dtype=object)
    for t in np.ndindex(shape): A[t] = fn(*t)
    for axis in range(len(shape)):
        V = np.moveaxis(A,axis,0)
        for j in range(1,len(V)): V[j:] = V[j:]-V[j-1:-1]
    for i,name in enumerate(("leading gamma","discriminant")):
        V = A[...,i]
        neg = np.argwhere(V<0)
        nz = np.argwhere(V!=0)
        print(label,name,"constant",V.flat[0],"nonzero",len(nz),
              "degrees",tuple(map(int,nz.max(axis=0))) if len(nz) else (),
              "negative",len(neg),
              ("first negative",tuple(map(int,neg[0])),V[tuple(neg[0])]) if len(neg) else "")

def pencil_grid(u,v):
    # m=1+u and q=m+1+v. Each gamma has total degree <=22.
    g = pencil(2+u+v,1+u)
    return g[-1],cubic_form(g)

certify("pencil",(88,88),pencil_grid)

def single_grid(q,X,Y):
    a,b,c = scaled_single(q,X,Y)
    return c,b*b-4*a*c

# With these substitutions deg_q(D*gamma)<=25+6*5=55;
# its degree in each other variable is <=5.
for d in range(1,5):
    certify("single d="+str(d),(110,10),
            lambda t,u: single_grid(t+2,(t+2)**6*(1+u),(t+2)**d))

def large_d(t,u,v):
    q = 2+t
    # Admissible u=q^(d-5)-1, v=q^(n-d-1)-1.
    return single_grid(q,q**6*(1+u)*(1+v),q**5*(1+u))

certify("single d>=5",(110,10,10),large_d)
```
