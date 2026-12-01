```python
from pathlib import Path
assert Path('duals.py').is_file(), (Path.cwd(), list(Path.cwd().glob('*')))
exec(Path('duals.py').read_text())
for q in (2,5,97,512,10009):
    g=gamma(7,cf(q,q**3))
    print('projective',q,rr(g),[round(i/g[0],7) for i in g])
for q in (3,17,97,1009):
    f=af(q,(q*q+1)//2)
    h=cache(None)(lambda S:product([(4,f)]*2,S))
    for r in (6,7,8):
        g=gamma(r,h)
        print('affine square',q,r,rr(g),[round(i/g[0],7) for i in g])
```
