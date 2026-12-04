```python
import itertools as it
import sympy as s
pairs = [(0,1),(2,3),(4,5),(6,7)]
bad = {frozenset(pairs[i]+pairs[j]) for i,j in it.combinations(range(4),2) if (i,j)!=(2,3)}
bases = [I for I in it.combinations(range(8),4) if frozenset(I) not in bad]
for i,j in [(0,1),(0,2)]:
    H = pairs[i]+pairs[j]
    O = tuple(k for k in range(8) if k not in H)
    f = s.symbols('f0:4')
    a,b,c = s.symbols('a b c')
    y = (a,b,c,-a-b-c)
    t = s.Symbol('t')
    vals = dict(zip(H,f)) | dict(zip(O,[t*z for z in y]))
    coeff = s.Poly(sum(s.prod(vals[k] for k in I) for I in bases),t)
    D = s.zeros(4)
    for k,l in it.combinations(range(4),2):
        p,q=sorted(set(range(4))-{k,l})
        D[k,l]=D[l,k]=s.expand(-coeff.nth(2)).coeff(f[p]).coeff(f[q])
    E=s.Matrix([[1,-1,0,0],[0,0,1,-1],[1,1,-1,-1]])
    print('H',i,j,'first order',coeff.nth(1),'squared-distance form (Hadamard coordinates):')
    print(s.simplify(-E*D*E.T/2))
    print('4 gradients on the complementary coordinates:', [sum(s.prod(vals[k] for k in I if k!=h) for I in bases if h in I).subs(t,0).expand() for h in O])
```

