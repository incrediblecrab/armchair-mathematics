```python
from functools import reduce
from itertools import permutations
import numpy as np
from sympy import ZZ, Poly, oo
from sympy.polys.rings import ring

R,t = ring("t",ZZ)
def at0(p):
    return int(p.get((0,),0))

def sign(p):
    if not p:
        return 0
    s=(at0(p)>0)-(at0(p)<0)
    if not s or (not all(s*v>=0 for v in p.values()) and
                 Poly(p.as_expr()).count_roots(0,oo)):
        raise ValueError(str(p))
    return s

def cut(rays,row,bit):
    groups=[[],[],[]]
    for x,m in rays:
        v=sum((b*y for b,y in zip(row,x)),R.zero)
        groups[1+sign(v)].append((x,m,v))
    neg,zero,pos=groups
    new=[(x,m) for x,m,_ in pos]+[(x,m|1<<bit) for x,m,_ in zero]
    for x,m,v in pos:
        for y,p,w in neg:
            face=m&p
            if face.bit_count()<len(row)-2 or sum((m0&face)==face for _,m0 in rays)!=2:
                continue
            z=[v*b-w*a for a,b in zip(x,y)]
            d=reduce(lambda f,g:f.gcd(g),(k for k in z if k))
            z=tuple(k.exquo(d) for k in z)
            if next(at0(k) for k in z if at0(k))<0:
                z=tuple(-k for k in z)
            new.append((z,face|1<<bit))
    return new

def rays_for(q):
    eye=np.array([[R(int(i==j)) for i in range(7)] for j in range(7)],dtype=object)
    a,B,T,c,h,i,l=eye
    def times(v,k):
        return np.array([x*k for x in v],dtype=object)
    rows=[B-3*h-times(i,q-2),B-times(h,q)-c,B-times(i,q)-c,
          T-h-4*i-times(l,q-4),T-7*i-times(l,q-6),
          a-2*c-times(B,q),a-2*c-times(T,q),
          times(a,q+1)-7*B-times(T,q*q+q-6),
          a-7*h-times(i,7*(q-2))-times(l,(q-2)*(q-4))]
    for j,w in zip((3,1,0),(h,i,l)):
        rows.extend([T-times(w,q),a-2*c-times(w,q*q),a-j*B-times(T,q+1-j)+times(w,q)])
    rays=[(tuple(v),127^(1<<k)) for k,v in enumerate(eye)]
    for bit,row in enumerate(rows,7):
        rays=cut(rays,row,bit)
    bit=7+len(rows)
    lift=[]
    for x,m in rays:
        lift.append(((*x,R.zero),m|(1<<bit)|((1<<(bit+1)) if not x[3] else 0)))
        if x[3]:
            lift.append(((*x,x[3]),m|(1<<(bit+1))))
    # Exact integrality split: if max(B,T)>=2 and c>=1 then a>=2q+2.
    # Otherwise B=c=1, T in {0,1}, all affine line weights are zero,
    # and Q=binom(a-1,3) with a>=q+2.
    row=(R.one,)+(R.zero,)*6+(-2*(q+1),)
    sliced=cut(lift,row,bit+2)
    return [x for x,_ in sliced]

def check(q):
    rays=rays_for(q)
    deg=max(e for r in rays for p in r for e, in p)
    K=max(sum(abs(int(v)) for v in p.values()) for r in rays for p in r)
    z=sum(abs(int(v)) for v in q.values())
    bound=6*K**3*(24+(7*z+z*(z*z+z+6))*6+24+(z+1)**2*z+
            (7*z*z+7*(z+2)*z*z+(z+2)*(z+4)*z*z+3)*
            (3*2*(1+2*z+1+2*z+8)+2*z*2*3))
    bits=bound.bit_length()+2
    base=1<<bits
    high=sum((base//2)<<(bits*k) for k in range(3*deg+6))
    def pack(p):
        return sum(int(v)<<(bits*e) for (e,),v in p.items())
    U=np.array([[pack(p) for p in r] for r in rays],dtype=object)
    v=pack(q)
    a,B,T,c,h,i,l,s=np.eye(8,dtype=object)
    terms=[(1,a-s,a-2*s,a-3*s),(-(v+1)*v*(v-1),s,s,s)]
    for N,b in [(7*v,B),(v*(v*v+v-6),T),(1,2*c)]:
        terms.append((-N,b,b-s,b-2*s))
    for N,w,S in [(7*v*v,h,3*B+(v-2)*T),
                   (7*(v-2)*v*v,i,B+v*T),
                   ((v-2)*(v-4)*v*v,l,(v+1)*T),(3,c,v*B+2*c)]:
        terms.extend([(-3*N,w,w-s,a+(2*v-1)*s-S),(-2*v*N,w,w-s,w-2*s)])
    A=np.zeros((8,8,8),dtype=object)
    for k,*vs in terms:
        for x,y,z1 in permutations(vs):
            A+=k*x[:,None,None]*y[None,:,None]*z1[None,None,:]
    H=(U@A.reshape(8,64)).reshape(-1,8,8)
    total=bad=zeros=0
    min0=None
    for j in range(len(U)):
        for k,row in enumerate(U[j:]@H[j],j):
            for g in row@U[k:].T:
                total+=1
                bad+=int(g<0 or bool(g&high))
                zeros+=int(g==0)
                v0=g%base
                min0=v0 if min0 is None else min(min0,v0)
    print("q, rays after discrete-gap cut, unordered triples, failed signs, zero polynomials, least constant:",
          str(q),len(U),total,bad,zeros,min0,flush=True)
    return not bad

check(R(8))
for q0 in (16,32,64):
    try:
        if check(q0+t):
            break
    except ValueError as exc:
        print("nonuniform DD sign at",q0,str(exc)[:160],flush=True)
    check(R(q0))
```
