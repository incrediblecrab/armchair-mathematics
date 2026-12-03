```python
from sympy.polys.rings import ring
from sympy import ZZ

# An exact cone of rational weights near the observed cut survivors.
# x,y,z >= 0: a >= 10b, b >= 10c, c >= 0.
R, x, y, z = ring("x,y,z", ZZ)
c = z
b = y + 10*c
a = x + 10*b
w = [a,b,c,c,b]*3
N = sum(w)
adj = [[j for j in range(15) if 4 <= (i-j)%15 <= 11] for i in range(15)]
def mulQ(v):
    return [sum(w[j]*v[j] for j in js) for js in adj]

deg = mulQ([1]*15)
inc = [wi*di for wi,di in zip(w,deg)]
P = sum(inc)
T, U = R.zero, R.zero
for i in range(15):
    for j in range(i,15):
        common = sum((w[h] for h in adj[i] if h in adj[j]), R.zero)
        pair = (1 if i == j else 2)*w[i]*w[j]
        if j in adj[i]:
            T += pair*common
        U += pair*common**2

def signs(label, p):
    neg = [(mon,int(k)) for mon,k in p.items() if k < 0]
    pos = [(mon,int(k)) for mon,k in p.items() if k > 0]
    print(label, "positive/negative monomials:", (len(pos),len(neg)),
          "pure y,z coefficients:", [(m,int(k)) for m,k in p.items()
                                       if sum(d != 0 for d in m)==1 and m[0]==0],
          "first negative:", neg[:1])

E = [sum(inc[(i+j)%15] for j in range(3)) for i in range(5)]
for i,e in enumerate(E):
    signs("e[%d]-e[1]"%i,e-E[1])
e = E[1]
F = 4*N**2*(4*N**2-6*P-6*e)+81*e**2
signs("minus best cut F",-F)
signs("positive density excess 9P-4N^2",9*P-4*N**2)
signs("Turan deficit 2N^2-3P",2*N**2-3*P)

# The trial vector is sqrt(w_i)*h_i on the symmetric quotient.
# Use one power iteration from an asymptotically correct positive profile.
h = mulQ([2,2,1,1,2]*3)
Qh = mulQ(h)
u = sum(wi*hi*qi for wi,hi,qi in zip(w,h,Qh))
v = sum(wi*hi**2 for wi,hi in zip(w,h))
ell = u**3-T*v**3
den = (U*v**4-u**4)*v**2
signs("untruncated L numerator",ell)
signs("D numerator",U*v**4-u**4)
signs("moment pass numerator",9*ell**2-(9*P-4*N**2)*den)
# Stronger test: certified moment margin >= (2N²/3-P)/3.
signs("one-third Turan deficit margin numerator",9*ell**2-(6*P-2*N**2)*den)

# Univariate certificate for strict cut failure at every a>=100, b=10,c=1.
import sympy as S
s = S.symbols("s")
def at10(p):
    return S.Poly.from_dict({(i,):sum(int(k) for (ix,j,h),k in p.items()
                                        if ix==i and j==0)
                              for i in {m[0] for m in p}},s)
print("a=100+s,b=10,c=1:  -max F =",at10(-F).as_expr())
print("a=100+s,b=10,c=1:  Turan deficit =",at10(2*N**2-3*P).as_expr(), "divided by 3")
print("same slice, moment margin divided by Turan deficit, limit as a grows:",
      S.limit(at10(9*ell**2-(9*P-4*N**2)*den).as_expr() /
              (3*at10(den).as_expr()*at10(2*N**2-3*P).as_expr()),s,S.oo))
```
