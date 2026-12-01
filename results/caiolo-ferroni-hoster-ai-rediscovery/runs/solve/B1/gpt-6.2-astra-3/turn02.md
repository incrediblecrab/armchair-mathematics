```python
from pathlib import Path
p=Path("dchow.py")
print(p.resolve(),p.exists(),flush=True)
exec(p.read_text())
for q in (2,3,7,31,97,512,10007):
 for N in (4,q**2,q**3):
  v=gamma(7,Cflags(q,N))
  print("C",q,N,rr(v),[round(float(a/v[0]),6) for a in v])
 for mode in ('gab','klein','pack'):
  if mode=='klein' and q%2==0:continue
  f=rank4(q,mode); g=prodflags(4,f,4,f)
  for r in (5,6,7,8):
   v=gamma(r,g)
   if not rr(v):print("FOUND",q,mode,r,v)
```

