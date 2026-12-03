```python
from math import comb, prod
import sympy as S

q, t = S.symbols("q t")
small, lift = (3, 2), (4, 3, 2)
Q = {
    small: {
        3: (q-t)**2*(t-1)**3*(t+1)*(q*t**2-1)*(q**3*t-1)/(q*t-1),
        2: (q+1)**2*(q-t)**2*(t-1)**3*(q*t**2-1)**2/(q*t-1)
    },
    lift: {
        4: -(q-t)*(t-1)**4*(t+1)*(q*t**2-1)*(q*t**3-1)*(q**2*t-1)**2*(q**2*t+1)*(q**2*t**3-1),
        3: (q-t)**2*(t-1)**4*(t+1)*(q*t**2-1)**2*(q**2*t**3-1)*(q**3*t-1)*(q**2*t**2+q*t+1),
        2: (q+1)**2*(q-t)**2*(t-1)**4*(q*t**2-1)**3*(q**2*t**3-1)*(q**2*t**2+q*t+1)
    }
}
extra = {
    small: (q-t)*(t-1)**2*(q*t-1)*(q*t+1)*(q*t**2-1),
    lift: -(t-1)**3*(q*t-1)**3*(q*t+1)*(q*t**2-1)**2*(q**2*t**3-1)*(q**2*t**2+q*t+1)
}

def numerator(tau, m):
    w = tau[0]
    Z = {j:t**(m+sum(row >= j for row in tau)) for j in range(1,w+1)}
    e = int(tau == small)
    clear = 1-q*t if e else 1
    # q^j-Z[j] represents q^j (1-q^{v_j}), v_j=km-j+k*tau'_j.
    T = sum(S.cancel(clear*Q[tau][j])*(q**j-q*Z[j])
            *prod(q**s-Z[s] for s in Z if s != j) for j in Q[tau])
    if m == (2 if tau == small else 3):
        T -= clear*q*(1-t)*extra[tau]*prod(q**s-Z[s] for s in Z)
    P = S.Poly(T, q,t,domain=S.ZZ)
    H = sum(tau)+1+w+e
    return P,H,e

def trim(a):
    while a and a[-1] == 0:
        a.pop()
    return a

def bracket(a,r):
    b = [0]*(len(a)+r)
    for i,x in enumerate(a):
        b[i] += x
        b[i+r] -= x
    for i in range(1,len(b)):
        b[i] += b[i-1]
    return trim(b)

def evaluate(tau,m,k,P,H,e):
    R, w = k*m, tau[0]
    a = [0]*(int(P.degree(q)+k*P.degree(t))+1)
    for (i,j),v in P.terms():
        a[i+k*j] += int(v)
    trim(a)
    for _ in range(H):
        for i in range(1,len(a)):
            a[i] += a[i-1]
        assert not a or a[-1] == 0, ("inexact 1-q division",tau,k,m)
        trim(a)
    for r in range(2,R-w):
        a = bracket(a,r)
    if e:
        r = k+1
        b = []
        for i,x in enumerate(a):
            b.append(x-(a[i-1] if i else 0)+(b[i-r] if i>=r else 0))
        assert not any(b[max(0,len(b)-r+1):]), ("inexact [k+1] division",tau,k,m)
        a = trim(b)
    sh = m*comb(k,2)-k-comb(w+1,2)
    if sh < 0:
        assert not any(a[:-sh])
        a = a[-sh:]
    elif a:
        a = [0]*sh+a
    mu = (R-1,)+tau
    D = sum(row-j-1+k*(1+sum(x>=j for x in mu[i+1:]))
            for i,row in enumerate(mu) for j in range(1,row+1))
    v = a+[0]*(D+1-len(a))
    assert len(v) == D+1 and v == v[::-1]
    if not a:
        return (D,"zero")
    lo = next(i for i,x in enumerate(a) if x)
    neg = [(i,x) for i,x in enumerate(a) if x<0]
    return (D,lo,len(a)-1,min(a[lo:]),a[lo:].count(0),neg[:1],
            v[D//2],sum(a))

for tau,m,ks in [(small,2,range(2,11)), (lift,3,range(2,11)),
                 (small,3,[2,3]), (small,4,[3]), (lift,4,[3])]:
    P,H,e = numerator(tau,m)
    print("tau,m,H,cleared_[k+1]",tau,m,H,e,flush=True)
    if m == (2 if tau==small else 3):
        print("attached numerator factors:", S.factor(P.as_expr()),flush=True)
    for k in ks:
        print("k",k,"(D,lo,hi,min,holes,first_negative,central,at_one)",
              evaluate(tau,m,k,P,H,e),flush=True)
```
