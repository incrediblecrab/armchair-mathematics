```python
from sympy.polys.rings import ring
from sympy.polys.polyerrors import ExactQuotientFailed
from sympy import QQ, groebner, symbols
from collections import Counter
import signal, time

R,x,y,z = ring("x,y,z", QQ)
def choices(a,b):
    return [a,b,a*b,a*a,b*b,a*a+b,a+b*b,
            a*b+b,a*b+a,a*a+a*b,b*b+a*b]
us = [z,y*z,z*z,z*z+y*z,(y+1)*z*z,y*z*z+y*z,z+y*y,z*z+y]
pool = {}
for i,u in enumerate(us):
    W=x+u
    for j,v in enumerate(choices(W,y)):
        T=z+v
        for k,w in enumerate(choices(W,T)):
            for l,e in enumerate(choices(W,y+w)):
                H=-v-e
                n=H.degree(z)
                if n not in (2,4): continue
                coeff=[R.zero for _ in range(n+1)]
                for (a,b,c),t in H.items(): coeff[c][a,b,0]=t
                if n==4:
                    L,D,C,B,A=coeff
                    try: beta=B.exquo(2*A)
                    except ExactQuotientFailed: continue
                    K=C-A*beta**2
                    if D!=beta*K: continue
                    p=A*z*z+K*z+L
                    G=z-p*(p+beta)
                else:
                    L,D,A=coeff
                    if A.degree(x)<=0 and A.degree(y)<=0: continue
                    try: beta,h=D.exquo(A),L.exquo(A)
                    except ExactQuotientFailed: continue
                    p=A*z
                    G=z-p*(p+beta)-h
                pool.setdefault((n,tuple(sorted(G.items()))),(G,p,beta,(i,j,k,l)))

# Exact coordinate test. If G_i - 1 = S G_j with S independent
# of variable j, integrate S in i to obtain V. Substitution j -> j-V
# then changes G to i + a polynomial independent of i.
xs=(x,y,z)
def elementary(G):
    ds=[G.diff(t) for t in xs]
    for i,d in enumerate(ds):
        if d and len(d)==1 and (0,0,0) in d: return "constant partial"
    for i in (2,0,1):
        for j in range(3):
            if i==j or not ds[j]: continue
            try: S=(ds[i]-1).exquo(ds[j])
            except ExactQuotientFailed: continue
            if S.degree(xs[j])<=0: return "integrable shear"
    return "remaining"

counts=Counter()
rows=[]
for (n,_),(G,p,beta,word) in pool.items():
    status=elementary(G)
    counts[n,status]+=1
    if status=="remaining": rows.append((n,G,p,beta,word))
print("exact classification:",dict(counts))
rows.sort(key=lambda t:(len(t[1]),max(map(sum,t[1].keys())),t[-1]))
for n,G,p,beta,word in rows[:15]:
    print("remaining",n,word,"terms",len(G),"p",p,"beta",beta)

# At a critical point of a quartic exchange w=2p+beta is invertible
# because w*p_z=1. Thus the equations below are equivalent there to
# the gradient equations, without expanding the square in G.
sx=symbols("x y z")
class TimedOut(Exception): pass
def stop(*_): raise TimedOut()
signal.signal(signal.SIGALRM,stop)
out=Counter()
deadline=time.monotonic()+80
for n,G,p,beta,word in rows:
    if time.monotonic()>deadline or sum(out.values())>=50: break
    if n==4:
        d=p.diff(z)
        eq=[1-(2*p+beta)*d]+[p.diff(t)+p*d*beta.diff(t) for t in (x,y)]
    else:
        eq=[G.diff(t) for t in xs]
    signal.alarm(3)
    try:
        gb=groebner([a.as_expr(*sx) for a in eq],*sx,order="grevlex",domain=QQ)
        if gb.contains(QQ.one.as_numer_denom()[0] if False else sx[0]**0):
            out["unit gradient ideal"]+=1
        else:
            s=symbols("s")
            sat=groebner([a.as_expr() for a in gb.polys]+[s*G.as_expr(*sx)-1],
                         s,*sx,order="grevlex",domain=QQ)
            if sat.contains(s**0): out["critical only at zero value"]+=1
            else:
                print("PROPER off-zero critical ideal:",word,sat)
                out["off-zero critical locus"]+=1
                break
    except TimedOut:
        out["timeout"]+=1
    finally:
        signal.alarm(0)
print("exact critical tests:",dict(out))
```
