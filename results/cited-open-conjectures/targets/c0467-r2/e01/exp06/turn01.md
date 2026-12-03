```python
from collections import Counter
from itertools import product
import sympy as S

t = S.symbols("t")
p = 5
classes = ((0, 0), (0, 1), (1, 0))  # identity, transposition, 3-cycle
sizes = (1, 3, 2)
irreps = {"1": (1, 1, 1), "eps": (1, -1, 1), "std": (2, 0, -1)}

# Q is Example 9.1. At height k and coordinate w, put ell=k-w.
# Its x-slice is x=b*(1,1,1)-a, with a_i>=0, sum(a)=ell/2, 0<=b<=ell/2.
# For fixed x, put m=max(x), y_i=m-x_i on each cycle, D=sum(cycle_length*y_i).
# Then j=ell-2D>=0 and -j/6 <= m <= D+j/3. Each such slice occurs for
# all k>=D+ceil(j/2). The y_i have minimum zero.
q = []
for lengths in ((1, 1, 1), (2, 1), (3,)):
    den = S.prod(1-t**a for a in lengths)
    A = (1-t**3)/den  # sum_y t^D
    J0 = (1+t)/(1-t)  # sum_{j>=0} t^ceil(j/2)
    J1 = sum(t**((a+1)//2) *
             (3*t**3/(1-t**3)**2 + (a//3)/(1-t**3))
             for a in range(6))  # floor(j/3)+floor(j/6), weighted as in J0
    E = ((A+t*S.diff(A, t))*J0 + A*J1)/(1-t)
    q.append(S.Poly(S.cancel((1-t)**2*den*E), t))
print("Q numerators (e,s,r):", [f.as_expr() for f in q])

# Row i+3*b represents r^i s^b. Each integer encodes one row's five bits.
even = [a for a in range(1 << p) if a.bit_count() % 2 == 0]
halves = [(a, b, a ^ b) for a, b in product(even, repeat=2)]
words = [(u+v, sum(a.bit_count() for a in u+v)//2)
         for u, v in product(halves, repeat=2)]
rot = [[((a << c) | (a >> (p-c))) & ((1 << p)-1)
        for a in range(1 << p)] for c in range(p)]

def rowmap(i, b):
    return tuple((i+(-1)**b*j) % 3 + 3*(b ^ d)
                 for d in range(2) for j in range(3))

def fixes(word, perm, c):
    return all(rot[c][word[j]] == word[perm[j]] for j in range(6))

box = {}
for h, (i, b) in enumerate(classes):
    perm = rowmap(i, b)
    for c in range(p):
        hist = Counter(d for w, d in words if fixes(w, perm, c))
        box[h, c] = S.Poly(sum(n*t**d for d, n in hist.items()), t)
    assert all(box[h, c] == S.Poly(1, t) for c in range(1, p))
print("code size:", len(words))
print("box numerators at column shift 0:", [box[h, 0].as_expr() for h in range(3)])
print("box numerators at every nonzero column shift:", [box[h, 1].as_expr() for h in range(3)])

rectangle = (3, 3, 0, 0, 0, 0)
print("rectangle stabilizer (i,b,c):",
      [(i,b,c) for i,b,c in product(range(3),range(2),range(p))
       if fixes(rectangle, rowmap(i,b), c)])

# Cone direct sum: fixed-point series and determinants both multiply.
phi = {(h,c): q[h]*B for (h,c), B in box.items()}
degree = phi[0,0].degree()
for label, ch in irreps.items():
    for twist, nonzero_sum in (("trivial", p-1), ("each nontrivial", -1)):
        m = sum(sizes[h]*ch[h]*(phi[h,0]+nonzero_sum*phi[h,1])
                for h in range(3))
        coeff = [m.nth(d) for d in range(degree+1)]
        assert all(a % (6*p) == 0 and a >= 0 for a in coeff)
        print(label, "x", twist, "multiplicities:", [a//(6*p) for a in coeff])

v = [phi[h,1].eval(1) for h in range(3)]
print("volume at (e,z),(s,z),(r,z):", v)
print("sign multiplicity forced on the z-fixed set:", (v[0]-3*v[1]+2*v[2])/6)
```
