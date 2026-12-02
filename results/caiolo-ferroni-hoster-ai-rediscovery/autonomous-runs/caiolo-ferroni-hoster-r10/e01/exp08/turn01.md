```python
from itertools import product
from math import comb, prod, lcm
from fractions import Fraction
import sympy as sp

caps = (2, 2, 2, 2, 3)
states = sorted((p for p in product(*(range(s+1) for s in caps)) if sum(p) < 7), key=sum)
top = len(states)
rank = list(map(sum, states)) + [7]
edges = [[j for j in range(i+1, top) if all(u <= v for u,v in zip(p, states[j]))]
         for i,p in enumerate(states)]

def direct(sizes):
    # For h = H*[:,top], the definitions give
    # (zeta^sgn - x (zeta^rev)^sgn) h = (1-x) (zeta^rev)^sgn[:,top].
    # Divide by 1-x before solving, so all arithmetic is polynomial.
    H = [None]*top + [[1]]
    for i in reversed(range(top)):
        p = states[i]
        d = 7-rank[i]
        h = [0]*d + [(-1)**d]
        for j in edges[i] + [top]:
            k = rank[j]-rank[i]
            n = 1 if j == top else prod(
                comb(N-u,v-u) for N,s,u,v in zip(sizes,caps,p,states[j]) if v < s)
            m = -((-1)**k)*n
            for b,c in enumerate(H[j]):
                for a in range(k+1):
                    h[a+b] += m*c
        assert h.pop() == 0 and h == h[::-1]
        H[i] = h
    h = H[0]
    g = []
    for j in range(4):
        g.append(h[j] - sum(g[k]*comb(6-2*k,j-k) for k in range(j)))
    return tuple(g)

# Use shifted variables u_i=a_i-3 and v=b-4. On the diagonal e_j=binom(4,j)u^j.
samples = {(u,v):direct((3+u,)*4+(4+v,)) for u in range(5) for v in range(3)}
def inv_vand(n):
    return sp.Matrix([[i**j for j in range(n)] for i in range(n)]).inv()
U,V = inv_vand(5), inv_vand(3)
T = [U*sp.Matrix(5,3,lambda i,j:samples[i,j][k])*V.T for k in range(4)]
C = {(j,k): tuple(Fraction(t[j,k])/comb(4,j) for t in T) for j in range(5) for k in range(3)}
scale = lcm(*(c.denominator for row in C.values() for c in row))
C = {jk:tuple(int(c*scale) for c in row) for jk,row in C.items()}
print("Rows are [t^0,...,t^3] of scale*R, where H*=(1+x)^6 R(x/(1+x)^2). Scale:",scale)
for jk,row in C.items():
    print(jk,row)

def elem(lines):
    e = [1,0,0,0,0]
    for a in lines:
        for j in range(4,0,-1):
            e[j] += (a-3)*e[j-1]
    return e

def interp(lines,b):
    e = elem(lines)
    return tuple(sum(C[j,k][p]*e[j]*(b-4)**k for j,k in C)//scale for p in range(4))

def disc(A,B,C,D):
    return B**2*C**2-4*A*C**3-4*B**3*D-27*A**2*D**2+18*A*B*C*D

for pars in [(3,3,3,3,4),(3,7,19,80,11),(4,9,23,101,37)]:
    g = direct(pars)
    assert g == interp(pars[:4],pars[4])
    print("Direct:",pars,"R:",g,"discriminant:",disc(*g))

# Search for two common separating rationals for all coefficient cubics.
cuts = sorted({Fraction(-p,q) for p in range(1,151) for q in range(1,101)})
def cut_signs(z):
    p,q = z.numerator,z.denominator
    return [A*q**3+B*p*q**2+C*p**2*q+D*p**3 for A,B,C,D in C.values()]
pos = [z for z in cuts if min(cut_signs(z))>0]
neg = [z for z in cuts if max(cut_signs(z))<0]
pairs = [(p,n) for p in pos for n in neg if p<n]
if pairs:
    p,n = min(pairs,key=lambda pair:sum(abs(z.numerator)+z.denominator for z in pair))
    print("Universal cuts (+ then -):",p,n,"integer sign margins:",min(cut_signs(p)),-max(cut_signs(n)))

# Independently expand the discriminant over the entire unbounded orthant.
# Encode u_i exponents in base 5: in a quartic product none exceeds 4.
P = [{} for _ in range(4)]
for bits in product(range(2),repeat=4):
    key = sum(b*5**i for i,b in enumerate(bits))
    for k in range(3):
        for h,c in enumerate(C[sum(bits),k]):
            if c:
                P[h][key+625*k] = c
def mul(p,q):
    out = {}
    for i,c in p.items():
        for j,d in q.items():
            out[i+j] = out.get(i+j,0)+c*d
    return out
A,B,F,D = P
BB,FF,AD = mul(B,B),mul(F,F),mul(A,D)
Delta = {}
for m,p,q in [(1,BB,FF),(-4,mul(A,F),FF),(-4,BB,mul(B,D)),(-27,AD,AD),(18,AD,mul(B,F))]:
    for k,val in mul(p,q).items():
        Delta[k] = Delta.get(k,0)+m*val
vals = list(Delta.values())
assert Delta[0] == scale**4*disc(*samples[0,0])
print("Discriminant coefficient signs (+,0,-), min, max, constant:",
      tuple(sum((v>0)-(v<0)==s for v in vals) for s in (1,0,-1)),min(vals),max(vals),Delta[0])

# Exact root isolation in the free plane size for one asymmetric slice.
v = sp.Symbol("v")
e = elem((3,7,19,80))
g = [sum(C[j,k][p]*e[j]*v**k for j,k in C) for p in range(4)]
f = sp.Poly(disc(*g),v)
print("Slice (3,7,19,80), v=b-4: degree, value at 0, roots on [0,infinity):",
      f.degree(), f.eval(0), f.count_roots(0,sp.oo))
```
