```python
from functools import reduce
from itertools import permutations
import numpy as np
from sympy import ZZ, Poly, oo
from sympy.polys.rings import ring

R,t = ring("t", ZZ)
def const(p):
    return int(p.get((0,), 0))

def uniform_sign(p):
    if not p:
        return 0
    v = const(p)
    if not v:
        raise ValueError("nonconstant sign at endpoint: "+str(p))
    sg = 1 if v > 0 else -1
    if not all(sg*z >= 0 for z in p.values()):
        if Poly(p.as_expr()).count_roots(0,oo):
            raise ValueError("sign change: "+str(p))
    return sg

def poly_rays(q0):
    q = q0+t
    eye = np.array([[R(int(i==j)) for i in range(7)] for j in range(7)], dtype=object)
    a,B,T,c,h,i,l = eye
    # Multiply vectors on the right by a polynomial (avoid PolyElement's
    # coercion of an entire numpy array).
    def mul(x,p):
        return np.array([v*p for v in x],dtype=object)
    rows = [B-3*h-mul(i,q-2), B-mul(h,q)-c, B-mul(i,q)-c,
            T-h-4*i-mul(l,q-4), T-7*i-mul(l,q-6),
            a-2*c-mul(B,q), a-2*c-mul(T,q),
            mul(a,q+1)-7*B-mul(T,q*q+q-6),
            a-7*h-mul(i,7*(q-2))-mul(l,(q-2)*(q-4))]
    for j,w in zip((3,1,0),(h,i,l)):
        rows.extend([T-mul(w,q),a-2*c-mul(w,q*q),a-j*B-mul(T,q+1-j)+mul(w,q)])
    rays = [(tuple(v),127^(1<<k)) for k,v in enumerate(eye)]
    nsign = 0
    for bit,row in enumerate(rows,7):
        groups = [[],[],[]]
        for x,m in rays:
            v = sum((b*y for b,y in zip(row,x)),R.zero)
            groups[1+uniform_sign(v)].append((x,m,v))
            nsign += 1
        neg,zero,pos = groups
        new = [(x,m) for x,m,_ in pos] + [(x,m|1<<bit) for x,m,_ in zero]
        for x,m,v in pos:
            for y,p,w in neg:
                face = m&p
                if face.bit_count()<5 or sum((m0&face)==face for _,m0 in rays)!=2:
                    continue
                z = [v*b-w*a for a,b in zip(x,y)]
                d = reduce(lambda f,g:f.gcd(g), (k for k in z if k))
                z = tuple(k.exquo(d) for k in z)
                if next(const(k) for k in z if const(k)) < 0:
                    z = tuple(-k for k in z)
                new.append((z,face|1<<bit))
        rays=new
    lifted = [(*r,s) for r,_ in rays for s in ([R.zero,r[3]] if r[3] else [R.zero])]
    print("q0, certified DD signs, rays, lifted rays",q0,nsign,len(rays),len(lifted),flush=True)
    return lifted

def tensor(q):
    a,B,T,c,h,i,l,s = np.eye(8,dtype=object)
    terms = [(1,a-s,a-2*s,a-3*s)]
    for N,b in [(7*q,B),(q*(q*q+q-6),T),(1,2*c)]:
        terms.append((-N,b,b-s,b-2*s))
    for N,w,S in [(7*q*q,h,3*B+(q-2)*T),
                   (7*(q-2)*q*q,i,B+q*T),
                   ((q-2)*(q-4)*q*q,l,(q+1)*T),(3,c,q*B+2*c)]:
        terms.extend([(-3*N,w,w-s,a+(2*q-1)*s-S),(-2*q*N,w,w-s,w-2*s)])
    A = np.zeros((8,8,8),dtype=object)
    for k,*vs in terms:
        for x,y,z in permutations(vs):
            A += k*x[:,None,None]*y[None,:,None]*z[None,None,:]
    return A

def check(q0):
    rays=poly_rays(q0)
    d=max(e for ray in rays for p in ray for e, in p)
    K=max(sum(abs(int(v)) for v in p.values()) for r in rays for p in r)
    # l1 coefficient norm is submultiplicative. Majorize all tensor factors
    # by replacing every subtraction with addition and ||q|| by q0+1.
    z=q0+1
    bound=6*K**3*(24 + (7*z+z*(z*z+z+6))*6+24
              +(7*z*z+7*(z+2)*z*z+(z+2)*(z+4)*z*z+3)
                  *(3*2*(1+2*z+1+2*z+8)+2*z*2*3))
    bits=bound.bit_length()+2
    base=1<<bits
    Hbits=sum((base//2)<<(bits*k) for k in range(3*d+6))
    def pack(p):
        return sum(int(v)<<(bits*e) for (e,),v in p.items())
    X=np.array([[pack(p) for p in r] for r in rays],dtype=object)
    C=tensor(q0+base)
    H=(X@C.reshape(8,64)).reshape(-1,8,8)
    triples=bad=0
    min0=None
    for j in range(len(X)):
        rows=X[j:]@H[j]
        for k,row in enumerate(rows,j):
            g=row@X[k:].T
            for n,v in enumerate(g,k):
                triples+=1
                # With the proven magnitude bound, no high digit bit is set
                # iff every power-basis coefficient is nonnegative.
                if v<=0 or v&Hbits or v%base==0:
                    bad+=1
                    if bad==1:
                        print("first inconclusive triple",j,k,n,flush=True)
                v0=v%base
                min0=v0 if min0 is None else min(min0,v0)
    print("max ray degree, l1 norm, radix bits, triples, inconclusive, least constant",
          d,K,bits,triples,bad,min0,flush=True)
    return not bad

for start in (8,16,32,64):
    try:
        if check(start):
            break
    except ValueError as exc:
        print("endpoint",start,str(exc)[:240],flush=True)
```
