```python
from sympy.polys.rings import ring
from sympy.polys.polyerrors import ExactQuotientFailed
from sympy import QQ, symbols, groebner
from itertools import product
from collections import Counter
import signal, time

R,x,y,z = ring("x,y,z", QQ)
ts=(x,y,z)
def choices(a,b):
    return [a,b,a*b,a*a,b*b,a*a+b,a+b*b,a*b+b,a*b+a,a*a+a*b,b*b+a*b]
us=[z,y*z,z*z,z*z+y*z,(y+1)*z*z,y*z*z+y*z,z+y*y,z*z+y]
def key(f): return tuple(sorted(f.items()))
def scalar(f): return all(m==(0,0,0) for m in f)
cache={}
def divisors(f,power):
    k=(key(f),power)
    if k not in cache:
        _,fac=f.factor_list()
        ds=[R.one]
        for g,e in fac:
            ds=[d*g**j for d,j in product(ds,range(e//power+1))]
        cache[k]=[d for d in ds if not scalar(d)]
    return cache[k]
def elementary(G):
    ds=[G.diff(t) for t in ts]
    if any(d and scalar(d) for d in ds): return True
    for i,j in product(range(3),repeat=2):
        if i==j or not ds[j]: continue
        for c in (1,-1):
            try: S=(ds[i]-c).exquo(ds[j])
            except ExactQuotientFailed: continue
            if S.degree(ts[j])<=0: return True
    return False

# Work over QQ[c]. The graph c=U-q(p(U)) is isomorphic over QQ[c]
# to Z-p(c+q(Z))=0: the inverse substitutions are Z=p(U), U=c+q(Z).
# A coordinate certificate for this last equation OVER QQ[c] proves
# G is a coordinate, not just that each fiber is an affine plane.
# Keep the coefficients of c separately. Move the equation through
# successive inverse charts of the known four-shear completion.
done={}
best={}
for i,u in enumerate(us):
    W=x+u
    for j,v in enumerate(choices(W,y)):
        T=z+v
        for k,w in enumerate(choices(W,T)):
            for l,e in enumerate(choices(W,y+w)):
                E=T+e
                H=z-E
                n=H.degree(z)
                if n not in (2,4): continue
                L,D,C=[H.coeff_wrt(z,r) for r in range(3)]
                candidates=[]
                if n==4:
                    B,A=[H.coeff_wrt(z,r) for r in (3,4)]
                    for d in divisors(A,2):
                        a=A.exquo(d*d)
                        try:
                            b=B.exquo(2*a*d)
                            k1=(C-a*b*b).exquo(d)
                        except ExactQuotientFailed: continue
                        if D!=k1*b: continue
                        q=d*z*z+b*z
                        candidates.append((a*z*z+k1*z+L,q,[E,-2*a*q-k1,-a]))
                else:
                    for d in divisors(C.gcd(D),1):
                        q=C.exquo(d)*z*z+D.exquo(d)*z
                        candidates.append((d*z+L,q,[E,-d]))
                for p,q,fc in candidates:
                    G=z-q.compose(z,p)
                    kk=(n,key(G))
                    if kk in done: continue
                    assert p.compose(z,q)==H
                    if kk not in best and elementary(G):
                        done[kk]="direct"
                        continue
                    inverse=[(x,x-u),(z,z-choices(x,y)[j]),
                             (y,y-choices(x,z)[k]),(z,z-choices(x,y)[l])]
                    for stage in range(5):
                        hit=next((t for t in ts if fc[0].diff(t) and
                                  scalar(fc[0].diff(t)) and
                                  all(not g.diff(t) for g in fc[1:])),None)
                        if hit is not None:
                            done[kk]="relative chart "+str(stage)
                            best.pop(kk,None)
                            break
                        cost=sum(len(g) for g in fc)
                        if kk not in best or cost<best[kk][0]:
                            best[kk]=(cost,(i,j,k,l),stage,fc,G,p,q)
                        if stage==4:
                            assert fc[0]==z
                        else:
                            t,s=inverse[stage]
                            fc=[g.compose(t,s) for g in fc]
print("coordinate certificates:",dict(Counter((n,v) for (n,_),v in done.items())))
print("still unresolved:",dict(Counter(n for n,_ in best)))
for (n,_),(cost,word,stage,fc,G,p,q) in sorted(best.items(),key=lambda kv:kv[1][0])[:16]:
    print("degree",n,"word",word,"chart",stage,"coefficients of Z-p(c+q(Z)):",*[str(g)[:160] for g in fc])

# The graph isomorphism preserves c. Relative singular points on
# Z-p(c+q(Z))=0 are therefore exactly critical points of G. Saturate by
# c itself, since it is the value of G on the graph.
sx,sy,sz,c,s=symbols("x y z c s")
xx=(sx,sy,sz)
class TimedOut(Exception): pass
def stop(*_): raise TimedOut()
signal.signal(signal.SIGALRM,stop)
out=Counter()
ideal_cache={}
deadline=time.monotonic()+80
for (n,_),(cost,word,stage,fc,G,p,q) in sorted(best.items(),key=lambda kv:kv[1][0]):
    if time.monotonic()>deadline: break
    kk=tuple(key(g) for g in fc)
    if kk not in ideal_cache:
        signal.alarm(3)
        try:
            h=sum(g.as_expr(*xx)*c**j for j,g in enumerate(fc))
            eq=[h]+[h.diff(t) for t in xx]+[s*c-1]
            gb=groebner(eq,*xx,c,s,order="grevlex",domain=QQ)
            status="unit saturated ideal" if gb.contains(s**0) else "PROPER saturated ideal"
        except TimedOut:
            status="timeout"
        finally:
            signal.alarm(0)
        ideal_cache[kk]=status
    status=ideal_cache[kk]
    out[n,status]+=1
    if status.startswith("PROPER"):
        print("OFF-ZERO CRITICAL POINT EXISTS",word,"p =",p,"q =",q,"basis =",gb)
        break
print("exact off-zero critical tests:",dict(out))
```
