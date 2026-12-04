```python
from sympy.polys.rings import ring
from sympy.polys.polyerrors import ExactQuotientFailed
from sympy import QQ
from collections import Counter

R,x,y,z = ring("x,y,z", QQ)
def choices(a,b):
    return [a,b,a*b,a*a,b*b,a*a+b,a+b*b,
            a*b+b,a*b+a,a*a+a*b,b*b+a*b]
us=[z,y*z,z*z,z*z+y*z,(y+1)*z*z,y*z*z+y*z,z+y*y,z*z+y]
def subst(f,t,g):
    return f.compose(t,g)
def scalar(f):
    return all(m==(0,0,0) for m in f)
def elementary(G):
    ts=(x,y,z)
    ds=[G.diff(t) for t in ts]
    if any(d and scalar(d) for d in ds): return True
    for i in range(3):
        for j in range(3):
            if i==j or not ds[j]: continue
            try: S=(ds[i]-1).exquo(ds[j])
            except ExactQuotientFailed: continue
            if S.degree(ts[j])<=0: return True
    return False

seen=set()
stats=Counter()
left=[]
samples={}
for i,u in enumerate(us):
    W=x+u
    for j,v in enumerate(choices(W,y)):
        T=z+v
        for k,w in enumerate(choices(W,T)):
            for l,e in enumerate(choices(W,y+w)):
                H=-v-e
                if H.degree(z)!=4: continue
                L,D,C,B,A=[H.coeff_wrt(z,d) for d in range(5)]
                try: beta=B.exquo(2*A)
                except ExactQuotientFailed: continue
                K=C-A*beta**2
                if D!=beta*K: continue
                p=A*z*z+K*z+L
                G=z-p*(p+beta)
                key=tuple(sorted(G.items()))
                if key in seen: continue
                seen.add(key)
                if elementary(G): continue
                word=(i,j,k,l)
                try: d=K.exquo(2*A)
                except ExactQuotientFailed:
                    left.append((word,"nonpolynomial shift",str(A),str(K)))
                    continue
                m=L-A*d*d+beta/2
                n=d-beta*beta/4
                # Both identities, including the direction of each shear.
                E0=z-A*(z*z+n)**2-m
                G0=z-(A*z*z+m)**2-n
                assert subst(E0,z,z+beta/2)==z-H
                assert subst(G0,z,z+d)==G
                result=None
                # Coordinate certificate: after invertible substitutions a
                # constant nonzero partial allows the last shear and scaling.
                for t in (x,y):
                    a=G0.diff(t)
                    if a and scalar(a):
                        result="center then constant partial"
                        break
                if result is None:
                    for h in (m,n):
                        for t in (x,y):
                            a=h.diff(t)
                            if not a or not scalar(a): continue
                            tail=h-a*t
                            change=(t-tail).exquo(a)
                            assert subst(h,t,change)==t
                            assert subst(change,t,h)==t
                            P=subst(G0,t,change)
                            for s in (x,y):
                                c=P.diff(s)
                                if c and scalar(c):
                                    result="center then base shear then constant partial"
                                    break
                            if result: break
                        if result: break
                if result:
                    stats[result]+=1
                    samples.setdefault(result,(word,str(A),str(m),str(n)))
                else:
                    left.append((word,str(A),str(m),str(n)))
print("distinct quartics:",len(seen))
print("new exact coordinate certificates:",dict(stats))
print("examples (word,A,m,n):",samples)
print("remaining (word,A,m,n):",len(left))
for row in left: print(row)
```
