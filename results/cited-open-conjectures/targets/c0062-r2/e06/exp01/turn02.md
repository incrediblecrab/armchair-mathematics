```python
from pathlib import Path
import sys, time, importlib.util
work = next(Path(".").glob("macdonald_prefix_*"))
sys.path.insert(0,str(work))
print("arithmetic backends:", {s:bool(importlib.util.find_spec(s)) for s in ("gmpy2","flint")})
src = r'''
from prefixcalc import *
import numpy as np
from pathlib import Path
import time
try:
    from gmpy2 import mpz as Z
except ImportError:
    Z=int

# q remains formal. Evaluate t at T; balanced base-T digits recover A.
# HHL/Haiman: H_{nu,lambda} is nonnegative, with l1 norm f^nu <= sqrt(n!).
# [s_nu]P_mu is an alternating sum of at most n! monomial coefficients
# (multiply by the Schur alternant). Each is a sum of <=n! tableau
# weights of l1 norm <=2^n. Including b_mu gives
# ||A||_1 <= p(n)*(n!)^(5/2)*2^(2n) < 2^129 for n<=14.
BITS=136
T=Z(1)<<BITS
def trim(v):
    while v and not v[-1]: v.pop()
    return v
def times(v,a,b):
    if not v: return []
    s=BITS*b
    if not a: return [z-(z<<s) for z in v]
    L=len(v)
    u=v+[0]*a
    for i,z in enumerate(v): u[i+a]-=z<<s
    return trim(u)
def divide(v,a,b):
    if not v: return []
    if not a:
        d=1-(T**b)
        q=[]
        for z in v:
            c,r=divmod(z,d)
            assert not r,("t division",b)
            q.append(c)
        return trim(q)
    s=BITS*b
    q=v[:]
    m=len(v)-a
    assert m>0
    for i in range(m): q[i+a]+=q[i]<<s
    assert not any(q[m:]),("q division",a,b)
    return trim(q[:m])
def apply(v,fac):
    for (a,b),e in fac.items():
        for _ in range(e): v=times(v,a,b)
    return v
@cache
def wdata(x,h):
    zz=strips(x)[h]
    weights=[]
    den=Counter()
    hl={}
    for z in zz:
        f=Counter(psifac(x,z))
        g=f.copy()
        g.update(cfac(x))
        g.subtract(cfac(z))
        den |= -g
        weights.append(g)
        # q=0 only factors with a=0 survive.
        v=prod((1-T**b)**e for (a,b),e in f.items() if not a and e>0)
        d=prod((1-T**b)**(-e) for (a,b),e in f.items() if not a and e<0)
        v,r=divmod(v,d)
        assert not r
        hl[z]=v
    return [(z,g+den,hl[z]) for z,g in zip(zz,weights)],den
def rows(x,H,J):
    hrow={}
    jrow={}
    for y in parts(sum(x)):
        if not dom(x,y): continue
        v=0
        j=[]
        data,den=wdata(x,y[0])
        for z,f,h in data:
            u=y[1:]
            if u not in J[z]: continue
            v+=h*H[z][u]
            add=apply(J[z][u],f)
            if len(j)<len(add): j.extend([0]*(len(add)-len(j)))
            for i,c in enumerate(add): j[i]+=c
        j=trim(j)
        for (a,b),e in den.items():
            for _ in range(e): j=divide(j,a,b)
        assert j and len(j)<=1+sum(v*(v-1)//2 for v in x)
        hrow[y],jrow[y]=v,j
    return hrow,jrow

def balanced(z):
    # Extract signed digits by adding a constant half-base digit everywhere.
    if not z: return []
    z=int(z)
    size=(z.bit_length()+BITS-1)//BITS+1
    half=1<<(BITS-1)
    raw=(z+half*((1<<(BITS*size))-1)//((1<<BITS)-1)).to_bytes(size*(BITS//8),'little')
    b=BITS//8
    return trim([int.from_bytes(raw[i:i+b],'little')-half for i in range(0,len(raw),b)])
def save(x,row,folder):
    out={}
    for y,qrows in row.items():
        vv=[balanced(c) for c in qrows]
        mat=np.zeros((len(vv),max(map(len,vv))),dtype=np.int64)
        for i,v in enumerate(vv): mat[i,:len(v)]=v
        out[','.join(map(str,y))]=mat
    np.savez_compressed(folder/('_'.join(map(str,x))+'.npz'),**out)
def build(N,folder,savefrom=14):
    H={():{():1}}
    J={():{():[1]}}
    start=time.monotonic()
    for n in range(1,N+1):
        for x in reversed(parts(n)):
            H[x],J[x]=rows(x,H,J)
            if n<savefrom: continue
            rem={y:v.copy() for y,v in J[x].items()}
            for y,v in rem.items():
                trim(v)
                assert v
                for z,h in H[y].items():
                    if z==y: continue
                    u=rem[z]
                    if len(u)<len(v): u.extend([0]*(len(v)-len(u)))
                    for i,c in enumerate(v): u[i]-=c*h
            save(x,rem,folder)
        print("degree",n,"elapsed",round(time.monotonic()-start,2),flush=True)
'''
(work/"packcalc.py").write_text(src)
from packcalc import *
folder=work/"numerators"
folder.mkdir(exist_ok=True)
build(14,folder,1)
```

