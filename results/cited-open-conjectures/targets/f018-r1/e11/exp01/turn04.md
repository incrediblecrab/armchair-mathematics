```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import product
from math import comb, prod
import numpy as np

# Use the common binomial w+ev on BOTH sides of the crossover:
# w+Y = (w+ev)+e(1+u)s, Jw+X = t(w+ev)+w(1+e)s.
# Set a=(1+u)s/v, b=(1+e)s/t. At i=m+h, after removing
# X^n (ev)^(-h), the coefficient is a sum of H a^p b^q with
# weights C(m,p) C(n,q) C(m+n-p-q,i-q). At fixed s-load g,
# p+q<=g even when m,n AND the offset h are unbounded.

O=(0,)*5
u,v,s,t,e=(tuple(int(i==j) for i in range(5)) for j in range(5))
def add(x,y): return tuple(a+b for a,b in zip(x,y))
def sub(x,y): return tuple(a-b for a,b in zip(x,y))
ev=add(e,v)
def poly(*xs): return Counter(xs)
def shift(P,x): return {add(y,x):z for y,z in P.items()}
def mul(P,Q,cap):
    out=defaultdict(int)
    for x,c in P.items():
        for y,d in Q.items():
            if x[2]+y[2]<=cap: out[add(x,y)]+=c*d
    return dict(out)
def C(n,k): return comb(n,k) if 0<=k<=n else 0
@lru_cache(None)
def fall(n,k): return prod(range(n-k+1,n+1))
J=poly(s,add(e,s),t)
Z=poly(v,add(e,v))+J+Counter(shift(J,u))
factors=(poly(O,u,v),poly(O,e,v,ev)+Counter(shift(J,u)),Z,poly(O,v,add(u,s),add(u,t)))
a=shift(poly(O,u),sub(s,v))
b=shift(poly(O,e),sub(s,t))

def profiles(H,g):
    pairs=[(p,q) for p in range(g+1) for q in range(g-p+1)]
    ds={}
    for p,q in pairs:
        if p: P=mul(ds[p-1,q],a,g)
        elif q: P=mul(ds[p,q-1],b,g)
        else: P=H
        ds[p,q]=P
    ret=defaultdict(dict)
    for idx,pq in enumerate(pairs):
        for k,x in ds[pq].items():
            if k[2]==g: ret[k][idx]=x
    return pairs,ret

def weights(m,n,i,pairs):
    return [C(m,p)*C(n,q)*C(m+n-p-q,i-q) for p,q in pairs]

def newton(A):
    for axis in range(3):
        V=np.moveaxis(A,axis,0)
        B=np.empty_like(V)
        for k in range(len(V)):
            B[k]=V[0]
            V=V[1:]-V[:-1]
        A=np.moveaxis(B,0,axis)
    return A.flatten().tolist()

@lru_cache(None)
def kernels(g,side):
    pairs=[(p,q) for p in range(g+1) for q in range(g-p+1)]
    # In each chamber deg_x,deg_y<=2g+1 and deg_z<=4g+1:
    # T=C(m,p)C(n,q)(i)_q(j)_p(i+j-p-q)_(g-p-q).
    shape=(2*g+2,2*g+2,4*g+2)
    grids=[[np.empty(shape,dtype=object) for _ in pairs] for h in range(3)]
    scale=[np.empty(shape,dtype=object) for _ in range(2)]
    for x,y,z in np.ndindex(shape):
        if side=="high": m,n,i,j=x+1,y+1+z,x+1+z,y+1
        else: m,n,i,j=x+1+z,y+1,x+1,y+1+z
        scale[0][x,y,z]=(i+1)*(j+1)
        scale[1][x,y,z]=i*j
        for ell,(p,q) in enumerate(pairs):
            k=C(m,p)*C(n,q)*fall(i+j-p-q,g-p-q)
            for off in (-1,0,1):
                grids[off+1][ell][x,y,z]=k*fall(i+off,q)*fall(j-off,p)
    # First compute an absolute digit bound without retaining coefficient lists.
    # A forward difference of total order d has abs <= 2^d max(grid).
    bound=(1<<sum(shape))*max(max(arr.max() for arr in gg) for gg in grids)**2*max(arr.max() for arr in scale)
    # All experiments below have sum(H coefficients) <= 2^40.
    bits=(bound.bit_length()+2*(40+g+len(pairs).bit_length())+7+7)//8*8
    width=bits//8
    bias=1<<(bits-1)
    mask=int.from_bytes((bias.to_bytes(width,'little'))*prod(shape),'little')
    def pack(A):
        cs=newton(A)
        return int.from_bytes(b''.join((x+bias).to_bytes(width,'little') for x in cs),'little')-mask
    cc={}
    lr={}
    for k in range(len(pairs)):
        for l in range(len(pairs)):
            if k<=l: cc[k,l]=pack(scale[0]*grids[1][k]*grids[1][l])
            lr[k,l]=pack(scale[1]*grids[0][k]*grids[2][l])
    return cc,lr,mask,bits,shape

def run(hp,gs):
    cap=max(gs)
    H=poly(O)
    for power,F in zip(hp,factors):
        for _ in range(power): H=mul(H,F,cap)
    assert sum(H.values())<=2**40
    for g in gs:
        pairs,P=profiles(H,g)
        keys=sorted({add(k,ev) for k in P}&{sub(k,ev) for k in P})
        def triple(key,m,n,i):
            return tuple(sum(weights(m,n,i+off,pairs)[k]*z for k,z in P.get(tgt,{}).items())
                         for off,tgt in [(-1,sub(key,ev)),(0,key),(1,add(key,ev))])
        if hp==(1,1,2,1):
            controls={1:((1,3,1,0,2),2,(670,2304,620)),
                      2:((0,3,2,-2,1),3,(6,450,1800)),
                      3:((1,3,3,-2,3),5,(14600,13440,1170))}
            if g in controls:
                key,i,expected=controls[g]
                got=triple(key,3,4,i)
                assert got==expected,(key,got,expected)
                print("full Ptolemy row control",g,i,got,flush=True)
        for side in ("low","high"):
            cc,lr,mask,bits,shape=kernels(g,side)
            bad=zero=small=0
            first=None
            for key in keys:
                left=P[sub(key,ev)]
                mid=P.get(key,{})
                right=P[add(key,ev)]
                D=sum((1+(k!=l))*val*z*cc[k,l] for k,val in mid.items() for l,z in mid.items() if k<=l)
                D-=sum(val*z*lr[k,l] for k,val in left.items() for l,z in right.items())
                if (mask+D)&mask!=mask:
                    bad+=1
                    if first is None:
                        for k in range(prod(shape)):
                            digit=(((D+mask)>>(k*bits))% (1<<bits))-(1<<(bits-1))
                            if digit<0:
                                first=(key,np.unravel_index(k,shape),digit)
                                break
                elif D==0: zero+=1
                # Check the normalization at a point not used for interpolation.
                if key==keys[len(keys)//2]:
                    x,y,z=shape
                    if side=="high": m,n,i,j=x+1,y+1+z,x+1+z,y+1
                    else: m,n,i,j=x+1+z,y+1,x+1,y+1+z
                    L,M,R=triple(key,m,n,i)
                    enc=D+mask
                    polyvalue=0
                    for k,abc in enumerate(np.ndindex(shape)):
                        co=(enc% (1<<bits))-(1<<(bits-1))
                        enc>>=bits
                        polyvalue+=co*prod(C(vv,aa) for vv,aa in zip(shape,abc))
                    assert polyvalue*C(m+n,i)**2==(i+1)*(j+1)*fall(m+n,g)**2*(M*M-L*R)
                for m in range(1,g-1):
                    for n in range(1,g-m):
                        for i in (range(1,m+1) if side=="low" else range(m+1,m+n)):
                            L,M,R=triple(key,m,n,i)
                            small+=bool(L*R)
                            if M*M<L*R:
                                print("REVERSAL",hp,m,n,i,key,(L,M,R),flush=True)
                                raise SystemExit
            print("H",hp,"s-load",g,side,"endpoint-compatible profiles",len(keys),
                  "negative Newton certificates",bad,"identically zero",zero,
                  "finite-triangle positive triples",small,"first",first,flush=True)

for hp,gs in [((1,1,2,1),range(5)),((3,2,1,2),range(5)),
              ((5,3,3,2),range(4)),((2,4,1,5),range(4))]:
    run(hp,gs)
```
