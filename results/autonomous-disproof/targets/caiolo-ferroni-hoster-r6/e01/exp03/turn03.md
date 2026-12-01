```python
from functools import cache
from math import comb, prod
import sympy as sp

def gaussian(q):
    @cache
    def G(n,j):
        if not 0 <= j <= n:
            return 0
        if j in (0,n):
            return 1
        return G(n-1,j-1) + q**j*G(n-1,j)
    return G

def weights(r,G):
    m = r-1
    stable = [s for s in range(1<<(m-1)) if not s & (s<<1)]
    W = {}
    for mask in range(1<<m):
        ranks = [j+1 for j in range(m) if mask & (1<<j)]
        j,k = (ranks[0],ranks[-1]) if ranks else (0,0)
        mult = prod(G(k-a,b-a) for a,b in zip(ranks,ranks[1:]))
        w = W.setdefault((j,k),[0]*(m//2+1))
        for s in stable:
            if not s & mask:
                i = s.bit_count()
                w[i] += (-1)**(m-i-len(ranks))*mult
    return W

def quad(g):
    a,b,c = g
    return b*b-4*a*c

def cubic(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

def pencil6():
    q = sp.Symbol("q")
    G = gaussian(sp.Poly(q,q,domain=sp.ZZ))
    W = weights(6,G)
    def at(t):
        g = [0]*3
        for (j,k),w in W.items():
            f = ((G(6,j)-t*G(5,j)+(t-1)*G(4,j))*G(6-j,k-j)
                 if j else 1)
            for i,a in enumerate(w):
                g[i] += f*a
        return g
    p,v = at(1),at(2)
    slope = [b-a for a,b in zip(p,v)]
    A,C = quad(slope),quad(p)
    B = quad(v)-A-C
    print("rank 6 gamma at (q,t)=(2,1):",[int(a.eval(2)) for a in p],flush=True)
    for name,P in [("A",A),("C",C),("4AC-B^2",4*A*C-B*B)]:
        h = next((h for h in range(2,31) if P.eval(h)>0
                  and min(P.shift(h).all_coeffs())>=0),None)
        print(name,"degree",P.degree(),"shift",h,"value at 2",P.eval(2),
              "exceptions",[(j,int(sp.sign(P.eval(j)))) for j in range(2,h or 2)],
              flush=True)
pencil6()

def setup(q):
    G = gaussian(q)
    W = weights(7,G)
    D = prod(q**6-q**i for i in range(6))
    terms = []
    for (j,k),w in W.items():
        if j:
            scale = q**(15-comb(k,2))*G(k,j)*prod(q**i-1 for i in range(k+1,7))
            terms.append((j,k,[a*scale for a in w]))
    def at(Z,L):
        X = Z*L
        fx,fz = [1],[1]
        for i in range(6):
            fx.append(fx[-1]*(X-q**i))
            fz.append(fz[-1]*(Z-q**i))
        g = [a*D for a in W[0,0]]
        for j,k,w in terms:
            f = (fx[j]-fz[j])*(fx[k]//fx[j])
            for i,a in enumerate(w):
                g[i] += f*a
        return g
    return at,D

def differences(v):
    a = []
    while v:
        a.append(v[0])
        v = [y-x for x,y in zip(v,v[1:])]
    return a

for q in (2,3,4,5,7,8,11,16,31,101):
    at,D = setup(q)
    if q==2:
        assert at(32,8)==[D*v for v in (207115650,1621815994,1994106880,221774850)]
    counts = []
    # Rectangles s>=a, n-s>=7-a cover all possible parameters.
    # Sample the degree-(24,24) discriminant in the binomial basis.
    for a in range(1,7):
        rows = [differences([cubic(at(q**a*(1+i),q**(7-a)*(1+j)))
                             for j in range(25)]) for i in range(25)]
        coeff = [c for col in zip(*rows) for c in differences(list(col))]
        assert coeff[0]>0
        counts.append((sum(c<0 for c in coeff),sum(c==0 for c in coeff)))
    print("rank 7 q",q,"(negative,zero) Newton coefficients by rectangle:",counts,flush=True)
```
