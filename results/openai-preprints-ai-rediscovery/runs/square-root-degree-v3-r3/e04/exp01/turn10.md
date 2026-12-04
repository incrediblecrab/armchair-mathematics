```python
from math import comb
from itertools import product
from functools import lru_cache

def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def K(n,k,d):
    return sum((-1)**j*ch(d,j)*ch(n-d,k-j) for j in range(k+1))
def row(n,k,shift,A,B,C):
    return A*K(n,k,1-shift)+B*K(n,k,3-shift)+C*K(n,k,5-shift)
def band(n,k,s):
    return abs(s)<=16*ch(n,k) and (16*ch(n,k)-s)%32==0
for n in range(2,14):
    for A in range(36,16*n+1,2):
        if n*(A-34)>A: continue
        for ep in (-1,1):
            # shell k=1 gives B in terms of E; E from 0..n.
            for E in range(n+1):
                B=40*ep-8*ep*E-2*A
                C=16*ep-A-B
                if not all(band(n,k,row(n,k,0,A,B,C)) for k in range(n//2+1)): continue
                vertices=[]
                for a in range(A-34,min(16,A-(n-1)*(A-34))+1):
                    for e in range(2):
                        for b in range(max((n-1)*(A-34-2*a)//2,(n-1)*(A-34)//2-A+a),(n-1)*(34-A)//2+1):
                            c=16*ep*e-a-b
                            if not all(band(n-1,k,row(n-1,k,0,A-a,B-b,C-c)+sg*row(n-1,k,1,a,b,c)) for sg in (-1,1) for k in range((n-1)//2+1)): continue
                            vertices.append((a,b,e))
                # Separate the desired aggregate (A,3B,E) from the n-fold sum
                # of the allowable one-vertex types with a short integer normal.
                sep=[]
                for u,v,w in product(range(-8,9),repeat=3):
                    peak=max((u*a+v*b+w*e for a,b,e in vertices),default=-10000)
                    if u*A+v*3*B+w*E>n*peak:
                        sep.append((abs(u)+abs(v)+abs(w),u,v,w,peak))
                print((n,A,B,C,E),len(vertices), min(sep) if sep else 'NONE')
```

