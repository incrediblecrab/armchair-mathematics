```python
from pathlib import Path
p=Path("dual.py")
print(p.resolve(),p.exists())
exec(p.read_text())
for q in (2,3,7,37,97,512,10007):
    for name,r,a in [('C',7,proj(q,6,q**3,7,True)),('uncoal',7,proj(q,6,q**3,7))]:
        g=gamma(r,a)
        print(name,q,rr(g),[float(i/g[0]) for i in g])
    for name,m in [('aff',(q*q+1)//2),('pack',q*q+q+1),('gab',q**3)]:
        a=affine(q,m,'gab' if name=='gab' else 'aff')
        B=prod(4,a,4,a)
        for R,c in [(8,B),(7,B[:64]),(7,prod(8,B,1,[1],7))]:
            g=gamma(R,c)
            print(name,R,q,rr(g),[round(i/g[0],8) for i in g])
```
