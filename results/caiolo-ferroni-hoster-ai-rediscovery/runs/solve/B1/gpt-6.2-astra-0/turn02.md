```python
from pathlib import Path
p=Path("cfh_math1.py")
print(p.exists())
if p.exists():
    exec(p.read_text())
    for q in (2,3,5,11,101,512,10007):
        for n in (4,q**3):
            g=gamma(7,proj(q,n))
            print("projective",q,n, [round(x/g[0],4) for x in g],nonreal(g))
    for q in (3,11,97,1009):
        f=aff(q,(q*q+1)//2).__getitem__
        h=multiply(4,f,4,f)
        for r in range(5,9):
            g=gamma(r,h);print("double",q,r,[round(x/g[0],4) for x in g],nonreal(g))
```
