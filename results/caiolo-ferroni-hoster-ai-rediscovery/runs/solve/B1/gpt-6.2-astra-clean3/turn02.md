```python
from pathlib import Path
p=Path("duals.py")
print(p.resolve(),p.exists(),flush=True)
exec(p.read_text())
for q in (2,5,97,1024):
 for N in (4,q**3):
    g=gamma(projective(q,N))
    print("C",q,N,real(g),[float(Fraction(i,g[0])) for i in g])
 A=affine(q,(q*q+1)//2)
 for r in (6,7,8):
    g=gamma(summed(A,A,r))
    print("A+A",q,r,real(g),[float(Fraction(i,g[0])) for i in g])
```
