```python
from collections import Counter
from functools import cache
from math import comb
import sympy as sp

# Global decagon. Compute both crossing arcs directly in the glued seed;
# try every other crossed seed diagonal before using the separator.
T=((0,4),(1,3),(1,4),(6,8),(0,6),(0,8),(0,5))
zero=(0,)*7
unit=[tuple(int(i==j) for i in range(7)) for j in range(7)]
def p(i,j): return arc(min(i,j),max(i,j))
@cache
def arc(a,b):
    if b==a+1 or (a,b)==(0,9): return {zero:1}
    if (a,b) in T: return {unit[T.index((a,b))]:1}
    k,(c,d)=next((k,e) for k,e in enumerate(T)
                 for c,d in (e,) if a<c<b<d or c<a<d<b)
    out=Counter()
    for f,g in ((p(a,c),p(b,d)),(p(a,d),p(b,c))):
        for i,x in f.items():
            for j,y in g.items():
                key=tuple(u+v-w for u,v,w in zip(i,j,unit[k]))
                out[key]+=x*y
    return dict(out)

def full_slice(t):
    m=2*t
    target=(1-t,t,-t-1,-m,m-1,0)
    f,g=p(2,9),p(3,7)
    lo=[min(a[i] for a in g) for i in range(6)]
    hi=[max(a[i] for a in g) for i in range(6)]
    for step in range(1,m+1):
        more=m-step
        low=[x-more*h for x,h in zip(target,hi)]
        high=[x-more*l for x,l in zip(target,lo)]
        out=Counter()
        for a,x in f.items():
            for b,y in g.items():
                k=tuple(u+v for u,v in zip(a,b))
                if all(l<=v<=h for l,v,h in zip(low,k,high)):
                    out[k]+=x*y
        f=out
    assert all(a[:6]==target for a in f)
    return dict(sorted((a[-1],x) for a,x in f.items()))

# Independent two-state computation at the identical off-axis exponents.
def states(t):
    m=2*t
    B=comb(m,t-1)
    D=comb(m,t)
    E=(t-1)*comb(m-1,t-1)
    # E = [u^(t+1)c^t] c^2 u (1+u+cz)^(m-1), apart from z shift.
    # The multinomial coefficient is (m-1)!/(t! (t-2)! 1!).
    assert E==B*(t*t-1)//m
    first=(m*(B+E),m*D,0)
    second=(B,D+m*B,m*D)
    return first,second

for t in (3,6,7,8,10):
    sl=full_slice(t)
    a,b=states(t)
    pred={j-t-2:x+y for j,(x,y) in enumerate(zip(a,b))}
    assert sl==pred,(t,sl,pred)
    x,y,z=sl.values()
    print("t,m",t,2*t,"full glued-seed slice",sl,"D",y*y-x*z,flush=True)
    if t==7:
        print("T",T,"M = p29 p37^14; off-axis",(-6,7,-8,-14,13,0),
              "two weighted states",a,b,flush=True)
t,v=sp.symbols("t v")
d=(4*t**2+3*t+1)**2-2*t**3*(t+2)*(t+1)
print("scaled determinant at t=7+v:",sp.expand(d.subs(t,7+v)),flush=True)
```
