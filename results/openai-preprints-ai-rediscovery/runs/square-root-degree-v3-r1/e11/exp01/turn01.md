```python
from math import comb
from fractions import Fraction

# n=d+1: the only forbidden Walsh coefficient is the full parity.
# An indicator is feasible iff it selects equally many even and odd vertices.
def layer_column(n,k):
    c=[1]
    for i in range(n):
        v,u=(1,3) if i<k else (3,1)
        c=[v*(c[h] if h<len(c) else 0)+u*(c[h-1] if h else 0)
           for h in range(len(c)+1)]
    # Formal division by 1+U, from the constant term upwards.
    # Top remainders cancel on every feasible indicator.
    q=[]
    for h in range(n):
        q.append(c[h]-(q[-1] if q else 0))
    return q

def extremum(n):
    q=[layer_column(n,k) for k in range(n+1)]
    best=Fraction(1); cert=None
    for j in range((n-1)//2+1):
        # Minimize the indicator coefficient: pair the two increasing lists.
        e=sorted((q[k][j],comb(n,k),k) for k in range(0,n+1,2))
        o=sorted((q[k][j],comb(n,k),k) for k in range(1,n+1,2))
        E=O=0; er=e[0][1]; orr=o[0][1]; tot=0; num=0
        while E<len(e) and O<len(o) and e[E][0]+o[O][0]<0:
            s=min(er,orr); num+=s; tot+=s*(e[E][0]+o[O][0])
            er-=s; orr-=s
            if not er:
                E+=1
                if E<len(e): er=e[E][1]
            if not orr:
                O+=1
                if O<len(o): orr=o[O][1]
        val=1-2*Fraction(tot,4**n*comb(n-1,j))
        if val>best: best,cert=val,(j,num)
    return best,cert

bad=[]
for n in range(2,61):
    val,cert=extremum(n)
    if val>1: bad.append((n,val,cert))
print("d=n-1, n=2..60, a=1/2: violations",bad[:5],"count",len(bad))
```
