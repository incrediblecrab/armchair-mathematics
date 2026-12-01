```python
from pathlib import Path
p=Path("matdual.py")
print(p.resolve(),p.exists(),flush=True)
if p.exists():
    exec(p.read_text())
    for q in (3,9,97,10007):
        for m in (0,1,(q*q+1)//2,q*q+q+1):
            f=affine(q,m)
            g=gam(fprod(f,f))
            z=[zneg(f,i) for i in range(1,5)]
            print(q,m, [round(i/g[0],4) for i in g],sp.sign(disc3(g)),[round(z[i]**2/(z[i-1]*z[i+1]),4) for i in (1,2)])
```
