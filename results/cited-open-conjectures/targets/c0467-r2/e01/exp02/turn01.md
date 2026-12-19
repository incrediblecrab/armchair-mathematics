```python
import sympy as sp

t = sp.symbols("t")
cycles = [(1, 1, 1), (2, 1), (3,)]  # identity, transposition, 3-cycle

# In the cone over Example 9.1, x_i=b-y_i, r=sum(y_i)=(k-w)/2,
# y_i>=0, 0<=b<=r, k>=r. Integrality forces frac(b)=frac(y_i)=q/6.
# Write y_i=m_i+q/6 and D=sum(m_i). Then floor(b) has
# D+floor(q/3)+1 choices, and k ranges from D+ceil(q/2) upwards.
F = []
for lengths in cycles:
    H = 1 / sp.prod(1 - t**l for l in lengths)  # series for D on fixed tuples
    E = sum(t**((q+1)//2) * ((1+q//3)*H + t*sp.diff(H, t))
            for q in range(6)) / (1-t)
    det = (1-t)**2 * sp.prod(1-t**l for l in lengths)
    F.append(sp.Poly(sp.cancel(det*E), t, domain=sp.ZZ))
print("Single-block numerators:", [p.as_expr() for p in F])

def D(x, y, w):
    return ((x+3*y+2*w)/6, (x-3*y+2*w)/6, (x-w)/3)

U = D(*(p.as_expr()**5 for p in F))
W = D(*(p.as_expr().subs(t, t**5) for p in F))
mult = [sp.Poly((u+c*w)/5, t, domain=sp.ZZ)
        for c in (4, -1) for u, w in zip(U, W)]
rows = [tuple(p.nth(i) for p in mult) for i in range(21)]
assert max(p.degree() for p in mult) == 20
assert rows == rows[::-1]
print("degree | trivial C5: triv,sign,std | each nontrivial C5: triv,sign,std")
for i in range(11):
    print(i, rows[i][:3], rows[i][3:])
print("Minima across degrees 0-20:", tuple(map(min, zip(*rows))))

v = tuple(p.eval(1) for p in F)
print("Volume at (s,1):", tuple(x**5 for x in v))
print("Volume at (s,z):", v)
# For a permutation character on X, (s,z) fixes exactly (X^C5)^s
# since ord(s) is coprime to 5. Thus this triple must be an S3 character.
print("Forced S3 multiplicities on X^C5:", D(*v))
```
