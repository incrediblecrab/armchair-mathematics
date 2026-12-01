```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

@cache
def G(n, d, s):
    if not 0 <= d <= n:
        return 0
    if d == 0 or d == n:
        return 1
    return G(n-1, d-1, s) + s**d * G(n-1, d, s)

def mu(d, s):
    return (-1)**d * s**(d*(d-1)//2)

@cache
def meet(n, k, m, h, s):
    # m-spaces meeting a fixed k-space in dimension h
    if not (0 <= h <= k <= n and 0 <= m-h <= n-k):
        return 0
    return G(k,h,s) * G(n-k,m-h,s) * s**((k-h)*(m-h))

@cache
def middle(q, a, k, b, e):
    # A <= F_q^5; K=A intersect F_q^3; W=A intersect F_2^5.
    # (a,k,b,e) are the dimensions of A,K,W,W intersect K.
    out = {}
    for ap in range(a+1):
        for kp in range(min(ap,k)+1):
            for bp in range(min(ap,b)+1):
                for ep in range(min(bp,kp,e)+1):
                    choices = meet(b,e,bp,ep,2)
                    if not choices:
                        continue
                    v = 0
                    # Invert containment of binary spaces T >= W' to impose exact trace W'.
                    for t in range(bp,ap+1):
                        for h in range(ep,min(e,t)+1):
                            v += (meet(b-bp,e-ep,t-bp,h-ep,2) * mu(t-bp,2)
                                  * meet(a-t,k-h,ap-t,kp-h,q))
                    assert v >= 0
                    if v:
                        out[ap,kp,bp,ep] = choices*v
    for ap in range(a+1):
        assert sum(v for u,v in out.items() if u[0]==ap) == G(a,ap,q)
    return out

@cache
def core(q,Q,l,k,lp,kp):
    # Q-subspaces B' <= B of dimension lp with a prescribed exact q-trace K' <= K.
    n = sum(G(k-kp,d,q)*mu(d,q)*G(l-kp-d,lp-kp-d,Q)
            for d in range(k-kp+1))
    assert n >= 0
    return n

def rank(T):
    a,k,b,e,l,j = T
    return a-k+l+j

def run(q,Q,expected_points):
    top = (5,3,5,3,3,2)
    @cache
    def down(T):
        a,k,b,e,l,j = T
        out = {}
        for (ap,kp,bp,ep),m in middle(q,a,k,b,e).items():
            for lp in range(kp,l+1):
                n = core(q,Q,l,k,lp,kp)
                if n:
                    for i in range(j+1):
                        u = (ap,kp,bp,ep,lp,i)
                        out[u] = m*n*G(j,i,2)*2**(i*(b-bp))
        assert out.pop(T)==1 and all(rank(u)<rank(T) for u in out)
        return out

    @cache
    def F(T):
        r = rank(T)
        if not r:
            return (1,)
        f = [0]*(r+1)
        for u,n in down(T).items():
            d = r-rank(u)
            w = -n*(-1)**d
            for i,c in enumerate(F(u)):
                for h in range(d+1):
                    f[i+h] += w*c
        return tuple(f)

    H = list(F(top))
    for u,n in down(top).items():
        d = 7-rank(u)
        for i,c in enumerate(F(u)):
            H[i+d] += n*(-1)**d*c
    assert H.pop()==0 and H==H[::-1]
    assert H[0]==2**11*q**7*Q**3

    @cache
    def flags(T, mask):
        if not mask:
            return 1
        r = mask.bit_length()
        return sum(n*flags(u,mask ^ (1<<(r-1))) for u,n in down(T).items() if rank(u)==r)
    beta = [flags(top,m) for m in range(64)]
    assert beta[1]==expected_points
    for i in range(6):
        for m in range(64):
            if m & (1<<i):
                beta[m] -= beta[m^(1<<i)]
    g = [0]*4
    for S in range(32):
        if not (S & (S<<1)):
            g[S.bit_count()] += beta[63^S]
    assert H == [sum(c*comb(6-2*i,h-i) for i,c in enumerate(g) if i<=h<=6-i)
                 for h in range(7)]

    z = sp.Symbol('z')
    P = sp.Poly.from_list(g[::-1],z)
    D = int(P.discriminant())
    ratio = Fraction(D,(g[1]*g[2])**2)
    chi = [0]*8
    for u,n in {**down(top), top:1}.items():
        r = rank(u)
        chi[7-r] += n*(-1)**r*F(u)[0]
    assert sp.Poly.from_list(chi[::-1],z).as_expr() == sp.expand(
        (z-1)*(z-Q)*(z-Q**2)*(z-q**3)*(z-q**4)*(z-32)*(z-64))
    print((q,Q), 'points',flags(top,1),'full flags',flags(top,63))
    print('H',H,'g',g)
    print('discriminant',D,'normalized',ratio,float(ratio),
          'negative roots',P.count_roots(-sp.oo,0),flush=True)

for case in [(2,4,141),(2,16,393),(4,4,437),(4,16,689)]:
    run(*case)
```
