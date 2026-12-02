```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp
from sympy.polys.rings import ring

R,Q = ring("q",sp.ZZ)
q = Q.as_expr()

def flag_gamma(k):
    # Independent of the WH* inversion: compute rank-selected flags, then Theorem 4.9.
    r = k+3
    @cache
    def gb(n,j):
        if j==0 or j==n: return R.one
        return gb(n-1,j-1)+Q**j*gb(n-1,j)
    end = [{}]
    flags = [[R.one,R.zero,R.zero,R.zero]]
    for mask in range(1,1<<(r-1)):
        rank = mask.bit_length()
        prev = mask^(1<<(rank-1))
        states = {}
        for d in range(3):
            j = rank-1-d
            if not 0<=j<=k: continue
            bit = (1,2,0)[d]
            if not prev:
                states[d,j,bit] = gb(k,j)*Q**((k-j)*(d+1))
            else:
                for (e,i,b),v in end[prev].items():
                    if e<=d and i<=j:
                        key = d,j,b|bit
                        states[key] = states.get(key,R.zero)+v*gb(k-i,j-i)*Q**((k-j)*(d-e))
        end.append(states)
        f = [R.zero for _ in range(4)]
        for (_,_,b),v in states.items(): f[b] += v
        flags.append(f)
    for i in range(r-1):
        for m in range(1<<(r-1)):
            if (m>>i)&1:
                flags[m] = [a-b for a,b in zip(flags[m],flags[m^(1<<i)])]
    G = [[R.zero for _ in range(4)] for _ in range((r-1)//2+1)]
    for s in range(1<<(r-2)):
        if not (s & (s<<1)):
            j = s.bit_count()
            G[j] = [a+b for a,b in zip(G[j],flags[((1<<(r-1))-1)^s])]
    return G

def shifted(f,h):
    return sp.Poly(f.as_expr(),q).shift(h).all_coeffs()
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

G = flag_gamma(2)
e0,en,eL,eI = [Q*b-2*a-Q**2*c for a,b,c in zip(*G)]
F = 2*eI+eL
print("independent rank-5 shifted minima at q=3:",
      [min(shifted(f,3)) for f in (-eL,-F,2*e0+6*en+6*F,
                                    2*e0+2*(Q+2)*en+(Q+2)*(Q+1)*F,2*en+(Q+1)*F)])
G = flag_gamma(4)
verts = [(u,6,v,w) for u in (0,2) for v,w in ((6,12),(6,6*(Q+1)),(3*(Q+1),6*(Q+1)))]
gs = [[dot(row,v) for row in G] for v in verts]
def clr(g,z,b):
    return sum(a*z**i*b**(3-i) for i,a in enumerate(g))
print("independent rank-7 shifted minima at q=2, outer and leading:",
      [min(shifted(clr(g,-Q,1),2)) for g in gs],[min(shifted(g[-1],2)) for g in gs])

# Seek a single rational inner separator with exact shifted-coefficient certificates.
ratios = sorted({Fraction(a,b) for b in range(2,81) for a in range(1,b)
                 if Fraction(7,20)<Fraction(a,b)<Fraction(43,100)},key=lambda t:(t.denominator,t.numerator))
found = False
for z,b in [((Q-1)**2,Q), (Q*(Q-1),Q+2), ((Q-1)**2,Q+1),
            (Q**2,Q+4), (Q*(Q-1),Q+1), (Q**2-Q+1,Q+3),
            (Q*(Q-1),Q+3), (Q**2-2*Q+2,Q+2)]:
    # Each shifted coefficient is a cubic in a/b; precompute its four entries.
    coeffs = []
    for g in gs:
        terms = [shifted(-gi*(-z)**i*b**(3-i),2)[::-1] for i,gi in enumerate(g)]
        coeffs.append([[int(t[j]) if j<len(t) else 0 for t in terms]
                       for j in range(max(map(len,terms)))])
    for s in ratios:
        a,d = s.as_integer_ratio()
        m = [d**3,a*d*d,a*a*d,a**3]
        mins = [min(dot(row,m) for row in block) for block in coeffs]
        if min(mins)>0:
            print("uniform inner t = -",s,"*",z,"/ (",b,"); vertex shifted minima:",mins)
            found = True
            break
    if found: break
if not found:
    print("q>=34 inner -4q/11 minima:",[min(shifted(-clr(g,-4*Q,11),34)) for g in gs])
    out=[]
    for h in range(2,34):
        hh = [[int(c.evaluate(Q,h)) for c in g] for g in gs]
        out.append(next(m for m in range(1,257) if all(clr(g,-m*h,256)<0 for g in hh)))
    print("inner -mq/256 at q=2,...,33, m =",out)

# Sharp asymptotic score along a half-density grid of parallel lines.
m=(q-1)/2
hist=(1,m*q,q**2+m,m*q*(q+1))
lead=[sp.Poly(dot([c.as_expr() for c in row],hist),q) for row in G]
print("rank-7 half-grid (degree, LC):",[(f.degree(),f.LC()) for f in lead])
t = sp.symbols("t")
p = sum(f.LC()*t**i for i,f in enumerate(lead))
print("limiting cubic",p,"disc",sp.discriminant(p,t),"normalized disc",
      sp.discriminant(p,t)/(lead[1].LC()*lead[2].LC())**2)
```
