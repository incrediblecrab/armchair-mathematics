```python
from pathlib import Path
assert Path('dc_search.py').exists()
exec(Path('dc_search.py').read_text())
print(chow(unif(3,4)),chow(pg(5,2)))
best={}
for r in (5,6,7,9,12):
 for q in (2,7,101,10007):
  for d in (r,r-2,(r+1)//2):
   for fam,G in [('g',pg),('a',ag)]:
    A=G(d,q)
    for n in (r,r*q,r*q**2,q**((r+1)//2),q**r):
     for t in (r,min(r,max(1,r-d)),max(2,r//2)):
      if d+t<r:continue
      h=chow(prodtr(A,unif(t,n),r))
      g=gamma(h); score,typ=margins(g)
      if typ==0 and score<0: print('CANDIDATE',r,q,d,fam,n,t,h);raise SystemExit
      if score<best.get(r,(999,))[0]:best[r]=(score,q,d,fam,n,t)
print(best)
```
