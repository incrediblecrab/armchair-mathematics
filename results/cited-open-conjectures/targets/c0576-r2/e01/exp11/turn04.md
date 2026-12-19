```python
from functools import reduce
from itertools import permutations
import numpy as np
from sympy import ZZ, Poly, oo
from sympy.polys.rings import ring

R,t = ring("t", ZZ)
def const(p):
    return int(p.get((0,), 0))

def sign(p):
    if not p:
        return 0
    sg = (const(p)>0)-(const(p)<0)
    assert sg and (all(sg*v>=0 for v in p.values()) or
                   Poly(p.as_expr()).count_roots(0,oo)==0), str(p)
    return sg

def cone(q):
    eye = np.array([[R(int(i==j)) for i in range(7)] for j in range(7)],dtype=object)
    a,B,T,c,h,i,l = eye
    def times(v,k):
        return np.array([x*k for x in v],dtype=object)
    rows = [B-3*h-times(i,q-2),B-times(h,q)-c,B-times(i,q)-c,
            T-h-4*i-times(l,q-4),T-7*i-times(l,q-6),
            a-2*c-times(B,q),a-2*c-times(T,q),
            times(a,q+1)-7*B-times(T,q*q+q-6),
            a-7*h-times(i,7*(q-2))-times(l,(q-2)*(q-4))]
    for j,w in zip((3,1,0),(h,i,l)):
        rows.extend([T-times(w,q),a-2*c-times(w,q*q),a-j*B-times(T,q+1-j)+times(w,q)])
    rays = [(tuple(v),127^(1<<k)) for k,v in enumerate(eye)]
    for bit,row in enumerate(rows,7):
        groups = [[],[],[]]
        for x,m in rays:
            v=sum((b*y for b,y in zip(row,x)),R.zero)
            groups[1+sign(v)].append((x,m,v))
        neg,zero,pos=groups
        new=[(x,m) for x,m,_ in pos]+[(x,m|1<<bit) for x,m,_ in zero]
        for x,m,v in pos:
            for y,p,w in neg:
                face=m&p
                if face.bit_count()<5 or sum((m0&face)==face for _,m0 in rays)!=2:
                    continue
                z=[v*b-w*a for a,b in zip(x,y)]
                d=reduce(lambda f,g:f.gcd(g),(k for k in z if k))
                z=tuple(k.exquo(d) for k in z)
                if next(const(k) for k in z if const(k))<0:
                    z=tuple(-k for k in z)
                new.append((z,face|1<<bit))
        rays=new
    return [x for x,_ in rays]

def tensor(q,sharp):
    a,B,T,c,h,i,l,s=np.eye(8,dtype=object)
    terms=[(1,a-s,a-2*s,a-3*s)]
    for N,b in [(7*q,B),(q*(q*q+q-6),T),(1,2*c)]:
        terms.append((-N,b,b-s,b-2*s))
    for N,w,S in [(7*q*q,h,3*B+(q-2)*T),
                   (7*(q-2)*q*q,i,B+q*T),
                   ((q-2)*(q-4)*q*q,l,(q+1)*T),(3,c,q*B+2*c)]:
        terms.extend([(-3*N,w,w-s,a+(2*q-1)*s-S),(-2*q*N,w,w-s,w-2*s)])
    if sharp:
        terms.append((-(q+1)*q*(q-1),s,s,s))
    A=np.zeros((8,8,8),dtype=object)
    for k,*vs in terms:
        for x,y,z in permutations(vs):
            A+=k*x[:,None,None]*y[None,:,None]*z[None,None,:]
    return A

def check(q,rays,index):
    # Marked case: try the stronger floor binom(q+1,3).
    # Unmarked boundary: if B or T is positive, lift by that integral weight instead.
    sharp=index==3
    r0=rays if sharp else [r for r in rays if not r[3]]
    X=[(*r,s) for r in r0 for s in ([R.zero,r[index]] if r[index] else [R.zero])]
    deg=max(e for r in X for p in r for e, in p)
    K=max(sum(abs(int(v)) for v in p.values()) for r in X for p in r)
    z=sum(abs(int(v)) for v in q.values())
    bound=6*K**3*(24+(7*z+z*(z*z+z+6))*6+24+(z+1)**2*z+
            (7*z*z+7*(z+2)*z*z+(z+2)*(z+4)*z*z+3)*
            (3*2*(1+2*z+1+2*z+8)+2*z*2*3))
    bits=bound.bit_length()+2
    base=1<<bits
    Hbits=sum((base//2)<<(bits*k) for k in range(3*deg+6))
    def pack(p):
        return sum(int(v)<<(bits*e) for (e,),v in p.items())
    U=np.array([[pack(p) for p in r] for r in X],dtype=object)
    C=tensor(pack(q),sharp)
    H=(U@C.reshape(8,64)).reshape(-1,8,8)
    total=bad=zeros=0
    first=None
    for j in range(len(X)):
        rows=U[j:]@H[j]
        for k,row in enumerate(rows,j):
            for n,g in enumerate(row@U[k:].T,k):
                total+=1
                zeros+=int(g==0)
                if g<0 or g&Hbits:
                    bad+=1
                    if first is None:
                        first=(j,k,n)
    print("q, lift cap, rays, triples, identically zero, failed coefficient tests, first failure:",
          str(q),("c: sharp floor" if sharp else "BT"[index-1]+": zero floor"),
          len(X),total,zeros,bad,first,flush=True)

for q in (R(8),16+t):
    rays=cone(q)
    for idx in (3,1,2):
        check(q,rays,idx)
```
