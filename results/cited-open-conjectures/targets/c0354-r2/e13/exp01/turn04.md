```python
from math import comb
from functools import cache
from collections import Counter
import sympy as sp

# Symbolic certificate for the comparison with the adjacent product.
# u=p/a, R=C(a-1,x)/W=u+d, T=(1-R)/(1+u).
u,d = sp.symbols("u d")
R = u+d
assert sp.expand((u+R)**2-u*R*(2+u-R)**2
                 - (d**2+u*R*d*(4-d))) == 0
print("joint-to-adjacent polynomial certificate: d^2 + u*R*d*(4-d)")

@cache
def tail(a,x):
    return sum(comb(a,h) for h in range(x+1))

@cache
def holes(p,x):
    a=p+2*x
    W,C=tail(a,x),comb(a-1,x)
    assert a*(W-C)==2*sum(h*comb(a,h) for h in range(x+1))
    assert a*C>=p*W
    if x:
        assert (a-1)*(W-4*tail(a-2,x-1))==(p-1)*C
    return a,W,C

def test(m,tmax):
    stats=Counter()
    tie=None
    for p in range(1,tmax+1):
        for q in range(1,tmax+1):
            P=[2*holes(p,x)[1]*holes(q,m-x)[1] for x in range(m+1)]
            M=max(P)
            ties=[i for i,v in enumerate(P) if v==M]
            if tie is None and min(p,q)>=2 and len(ties)>1:
                tie=(p,q,ties,M)
            for x,Px in enumerate(P):
                a,W,C=holes(p,x)
                k=m+1-x
                b=q+2*k-1
                L,D=tail(b,k-1),comb(b,k)
                assert Px==W*(L+comb(b-1,k-1))
                N,F=a*(W-C),(a+p)*W  # T=N/F
                if N*(b-k)<=F*k:
                    stats["second star exact"]+=1
                else:
                    stats["adjacent certificate"]+=1
                    assert x>0 and b>2*k
                    # g=(1-T)/(1+T). Check alpha<=g^2 and 1+2L/D<=1/g.
                    assert (p-1)*C*(F+N)**2 <= (a-1)*W*(F-N)**2
                    assert (D+2*L)*(F-N) <= D*(F+N)
                    assert (P[x-1]-W*L)*(F+N) >= W*D*N
                    HS=W*L+(W-C)//2*D
                    stats["hole star beats local product"]+=HS>Px
    print("slack",2*m+1,dict(stats),"first tied (p,q,splits,M)",tie,flush=True)

for m in (4,8,16,32,64,128):
    test(m,24)
```
