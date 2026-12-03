```python
from math import comb
from collections import Counter
def ch(n,k):
    return comb(n,k) if 0<=k<=n else 0
def K(n,j,k):
    return sum((-1)**s*ch(j,s)*ch(n-j,k-s) for s in range(k+1))
N=[0,6,33,58,26,100,687,1716]
N+= [ch(14,k)-N[14-k] for k in range(8,15)]
def coordtypes():
    for A in range(-3,9):
        if (A-2)*(A-3)>20: continue
        for B in range(-110,21):
            for t in (0,1):
                C=16*t-A-B
                h=[0]
                for k in range(14):
                    D=A*K(13,0,k)+B*K(13,2,k)+C*K(13,4,k)
                    v=D//16-h[-1]+N[k]
                    if D%16 or not (max(0,N[k+1]-ch(13,k+1))<=v<=min(N[k+1],ch(13,k))): break
                    h.append(v)
                else: yield (A,B,C,t),tuple(h)
T=dict(coordtypes())
print(len(T))
for key,h in T.items(): print(key,h[1:8])
```

