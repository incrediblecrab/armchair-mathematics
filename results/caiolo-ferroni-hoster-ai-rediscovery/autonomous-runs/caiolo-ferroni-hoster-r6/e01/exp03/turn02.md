```python
from functools import cache
from math import comb, prod
import sympy as sp

def gaussian(q):
    @cache
    def G(n,j):
        if j < 0 or j > n:
            return 0
        if j == 0 or j == n:
            return 1
        return G(n-1,j-1) + q**j * G(n-1,j)
    return G

def groups(r,G):
    # Theorem 4.9 followed by flag h-to-f inversion.
    m = r-1
    stable = [s for s in range(1<<(m-1)) if not (s & (s<<1))]
    groups = {}
    for mask in range(1<<m):
        ranks = [i+1 for i in range(m) if mask & (1<<i)]
        j,k = (ranks[0],ranks[-1]) if ranks else (0,0)
        mult = prod(G(k-a,b-a) for a,b in zip(ranks,ranks[1:]))
        w = groups.setdefault((j,k),[0]*(m//2+1))
        for s in stable:
            if not (s & mask):
                h = s.bit_count()
                w[h] += (-1)**(m-h-len(ranks))*mult
    return groups

def pencil_gamma(q,r,t):
    G = gaussian(q)
    g = [0]*((r-1)//2+1)
    for (j,k),w in groups(r,G).items():
        f = ((G(r,j)-t*G(r-1,j)+(t-1)*G(r-2,j))*G(r-j,k-j)
             if j else 1)
        for h,a in enumerate(w):
            g[h] += a*f
    return g

def quad(g):
    a,b,c = g
    return b*b-4*a*c

def cubic(g):
    d,c,b,a = g
    return b*b*c*c-4*a*c**3-4*b**3*d-27*a*a*d*d+18*a*b*c*d

z = sp.Symbol("q")
Q = sp.Poly(z,z,domain=sp.ZZ)
p = pencil_gamma(Q,6,1)
p2 = pencil_gamma(Q,6,2)
slope = [b-a for a,b in zip(p,p2)]
A,C = quad(slope),quad(p)
B = quad(p2)-A-C
V = 4*A*C-B*B
print("rank-6 pencil: D(1+u)=A*u^2+B*u+C; all-real-u test")
for name,P in [('A',A),('C',C),('4AC-B^2',V)]:
    shift = next((h for h in range(2,101)
                  if min(P.shift(h).all_coeffs()) >= 0 and P.eval(h)>0),None)
    print(name,"degree",P.degree(),"positive-coefficient shift",shift,
          "value at 2",P.eval(2))
    if shift and shift > 2:
        print("integer signs before shift",[(i,sp.sign(P.eval(i))) for i in range(2,shift)])
print("gamma at q=2,t=1:",[v.eval(2) for v in p],flush=True)

def setup_flat(q,r=7):
    G = gaussian(q)
    weights = groups(r,G)
    m = r-1
    D = prod(q**m-q**i for i in range(m))
    powers = [q**i for i in range(m)]
    w0 = [a*D for a in weights[0,0]]
    terms = []
    for (j,k),w in weights.items():
        if j:
            # D / (denominator of G(n,j) times denominator of G(n-j,k-j))
            scale = q**(comb(m,2)-comb(k,2))*G(k,j)*prod(q**i-1 for i in range(k+1,m+1))
            terms.append((j,k,[a*scale for a in w]))
    def at(Z,L):
        # Z=q^s, L=q^(n-s), X=q^n; polynomially extend both variables.
        X = Z*L
        fx = [1]
        fz = [1]
        for a in powers:
            fx.append(fx[-1]*(X-a))
            fz.append(fz[-1]*(Z-a))
        g = w0[:]
        for j,k,w in terms:
            f = (fx[j]-fz[j])*(fx[k]//fx[j])
            for i,a in enumerate(w):
                g[i] += f*a
        return g
    return at,D

def newton(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a,b in zip(values,values[1:])]
    return out

# Cover s,c=n-s>=1, s+c>=7 by six rectangles s>=s0,c>=7-s0.
# On each, u=q^(s-s0)-1 and v=q^(c-7+s0)-1 are nonnegative integers.
# The discriminant of the scaled gamma cubic has bidegree <=(24,24).
# Its exact binomial-basis coefficients are the mixed forward differences.
for q in [2,3,4,5,7,8,11,16,31,101]:
    at,D = setup_flat(q)
    if q == 2:
        assert at(2**5,2**3) == [D*h for h in (207115650,1621815994,1994106880,221774850)]
    outcomes = []
    for s0 in range(1,7):
        c0 = 7-s0
        rows = [newton([cubic(at(q**s0*(1+u),q**c0*(1+v)))
                        for v in range(25)]) for u in range(25)]
        cols = [newton(list(col)) for col in zip(*rows)]
        neg = [(u,v) for v,col in enumerate(cols) for u,a in enumerate(col) if a<0]
        zero = sum(a==0 for col in cols for a in col)
        assert cols[0][0]>0
        outcomes.append((s0,len(neg),zero,neg[:1]))
    print("rank 7 q =",q,"(s0, negative coeffs, zeros, first negative):",outcomes,flush=True)
```
