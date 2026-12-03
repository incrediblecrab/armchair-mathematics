```python
from math import gcd, isqrt
from itertools import product
import json, zlib, base64

units = {13: ((1,1),(23,17,12,9)),
         29: ((2,1),(1003,457,432,197)),
         61: ((17,5),(1431426452985051,420374148116525,512196468814780,150419292445865)),
         109: ((118,25),(38059147783,8063116965,11778837624,2495435421))}
records = []
def dot(a,b):
    return sum(x*y for x,y in zip(a,b))
def gs(rows):
    us, ns, ms = [], [], []
    for v in rows:
        w = list(v)
        m = []
        for u,n in zip(us,ns):
            t = dot(v,u)/n
            m.append(t)
            w = [a-t*b for a,b in zip(w,u)]
        us.append(w); ns.append(dot(w,w)); ms.append(m)
    return ns,ms
def det3(a,b,c):
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

for k,(eps,W) in units.items():
    ds = {x**4-k*y**4 for x in range(1,17) for y in range(1,5)
          if gcd(x,k*y)==1 and 0<abs(x**4-k*y**4)<=512
          and isqrt(abs(x**4-k*y**4))**2!=abs(x**4-k*y**4)}
    # Order basis 1,h,t,ht with t=k^(1/4), h=(1+t^2)/2.
    m=(k-1)//4
    def mul(u,v):
        a,b=u; c,d=v
        return (a*c+m*b*d,a*d+b*c+b*d)
    def sub(u,v):
        return (u[0]-v[0],u[1]-v[1])
    def conj(u):
        return (u[0]+u[1],-u[1])
    def sign(u):
        a,b=u; A=2*a+b
        if A*b<0:
            return ((A>0)-(A<0))*((A*A>k*b*b)-(A*A<k*b*b))
        return (A+b>0)-(A+b<0)
    rt=(-1,2)
    C,D=W[:2],W[2:]
    assert sub(mul(C,C),mul(rt,mul(D,D)))==(1,0)
    assert abs(mul(eps,conj(eps))[0])==1
    eps2=mul(eps,eps)
    # Multiply p+qt by powers of eps,W so that 1<=|z|<eps
    # at the complex place and 1<=r0/sqrt(|r0*r1|)<W at the real places.
    # This only needs two explicit units, NOT a full unit-group computation.
    eb=eps[0]+6*eps[1]
    wb=dot(W,(1,6,4,24))
    H=1<<384; S=1<<150
    t=isqrt(isqrt(k*H**4))
    h=(H+isqrt(k*H*H))//2
    hc=H-h
    embs=((H,h,t,h*t//H),(H,h,-t,-(h*t//H)),
          (H,hc,0,0),(0,0,t,hc*t//H))
    sols=set()
    nboxes=0
    for j in range(eb.bit_length()):
        # 2^j<=|z|<2^(j+1); r0 >= 1/|z| and r0 <= sqrt(512)*W/2^j.
        basis=[[int(r==c) for c in range(4)] for r in range(4)]
        for i in range(-j-1,(32*wb).bit_length()-j):
            nboxes+=1
            # 2^i<=r0<2^(i+1), |r1|<=512/2^(2j+i).
            exps=(i+1,9-2*j-i,j+1,j+1)
            E=[tuple(v>>(384-150+e) for v in row) for row,e in zip(embs,exps)]
            def row(v):
                return [dot(v,u) for u in E]
            R=[row(v) for v in basis]
            def flrows():
                return [[x/S for x in rr] for rr in R]
            r=1
            while r<4:
                for l in range(r-1,-1,-1):
                    _,mu=gs(flrows())
                    n=round(mu[r][l])
                    if n:
                        basis[r]=[a-n*b for a,b in zip(basis[r],basis[l])]
                        R[r]=[a-n*b for a,b in zip(R[r],R[l])]
                nu,mu=gs(flrows())
                if nu[r]>=(0.75-mu[r][r-1]**2)*nu[r-1]:
                    r+=1
                else:
                    R[r],R[r-1]=R[r-1],R[r]
                    basis[r],basis[r-1]=basis[r-1],basis[r]
                    r=max(1,r-1)
            # Exact inverse-box enumeration. The embedding truncation error per
            # entry is <2 in S-scaled coordinates. Every normalized element
            # has coefficients <2^75: recover A,B from the two real places
            # and A',B' from the complex place, then use h-h'=sqrt(k).
            # Thus padding by 2^80 dominates the entire truncation error.
            rad=S+(1<<80)
            cof=[]
            for l in range(4):
                minor=R[:l]+R[l+1:]
                cof.append([(-1)**(l+v)*det3(*(rr[:v]+rr[v+1:] for rr in minor))
                            for v in range(4)])
            det=abs(dot(R[0],cof[0]))
            assert det
            bounds=[rad*sum(map(abs,cr))//det for cr in cof]
            # Split the box into two pairs of coefficients for cheap filtering.
            tails=[tuple(c*R[2][v]+d*R[3][v] for v in range(4))+(c,d,)
                   for c in range(-bounds[2],bounds[2]+1)
                   for d in range(-bounds[3],bounds[3]+1)]
            for a,b in product(range(-bounds[0],bounds[0]+1),range(-bounds[1],bounds[1]+1)):
                x,y,z,u=(a*R[0][v]+b*R[1][v] for v in range(4))
                for X,Y,Z,U,c,d in tails:
                    if not (0<=x+X<=rad and abs(y+Y)<=rad and
                            abs(z+Z)<=rad and abs(u+U)<=rad):
                        continue
                    v=tuple(dot((a,b,c,d),col) for col in zip(*basis))
                    A,B=v[:2],v[2:]
                    if sign(A)<0 or sign(B)<0:
                        continue
                    N=sub(mul(A,A),mul(rt,mul(B,B)))
                    Nbar=conj(N)
                    norm=mul(N,Nbar)[0]
                    if norm not in ds or sign(sub(Nbar,(1,0)))<0 or sign(sub(Nbar,eps2))>=0:
                        continue
                    if (sign(sub(mul(A,C),mul(rt,mul(B,D))))>=0 and
                        sign(sub(mul(B,C),mul(A,D)))>=0):
                        continue
                    sols.add((norm,)+v)
    assert {v[0] for v in sols}==ds
    print("ORBITS",k,"boxes",nboxes,"counts",
          [(d,sum(v[0]==d for v in sols)) for d in sorted(ds)],flush=True)
    records.extend((k,)+v for v in sorted(sols))
print("REPS",len(records),base64.b85encode(zlib.compress(json.dumps(records,separators=(',',':')).encode(),9)).decode())
```
