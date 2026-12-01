```python
import sys
sys.path.insert(0,'/tmp')
from cfh_search import *
from pathlib import Path
p=Path('/tmp/cfh_more.py')
p.write_text('''
from cfh_search import *

def affine(q,m):
    n=q**4
    L=q**3*(q+1)*(q*q+1); P=q*q*(q*q+1)*(q*q+q+1); B=m*q*q*(q*q+1)
    # types 0,point,long line,2-line,plane,enlarged plane,triangle,top
    rows=[{0:1},{0:1,1:1},{0:1,1:q,2:1},{0:1,1:2,3:1},
          {0:1,1:q*q,2:q*q+q,4:1},{0:1,1:q*q+1,2:q*q+q,3:q*q,5:1},{0:1,1:3,3:3,6:1},
          {0:1,1:n+m,2:L,3:n*m+comb(m,2),4:P-B,5:B,6:n*comb(m,2)+comb(m,3),7:1}]
    return Lat([0,1,2,2,3,3,3,4],rows)

def trisq(q,N):
    A=PG(6,q); B=U(7,N)
    block=PG(3,q)*PG(4,1)
    C=(A*B).trunc(7); c=q**6*comb(N,4)
    h=[x-c*y for x,y in zip(C.H(),block.H())]
    return h
''')
from cfh_more import *
for q in [3,31,97,1021]:
    A=affine(q,(q*q+1)//2)
    D=A.Zdual(8)
    print(q,'Z ratios', [round(D[i]**2/(D[i-1]*D[i+1]),3) for i in range(2,7)])
    for k in (6,7,8):
        g=gamma((A*A).trunc(k).H())
        print(k,[round(g[i]**2/g[i-1]/g[i+1],3) for i in range(1,len(g)-1)],rr(g))
for q in [3,13,127,1021]:
    h=trisq(q,q**3)
    print('projective',q,rr(gamma(h)),[round(v/h[0],3) for v in gamma(h)])
```

