```python
from itertools import product
from math import comb
from time import monotonic
from fractions import Fraction
import numpy as np

# Parametrize the ENTIRE strict Ingleton-violating cone in this orientation.
# In coverage coordinates f(J)=sum_{S intersecting J} w_S, the elemental
# submodularity inequalities are sums of w_S. Put p=w12, A=-w134, B=-w234,
# g=A+B-p-w34 (the Ingleton gap). Then a=A-p-g, b=B-p-g >= 0.
# The other independent nonnegative slacks give the rank-one generators below.
bits=(1,2,4,8)
M=range(16)
ids=[[i for i in range(4) if (1<<i)&m] for m in M]
sub=[[k for k in range(m) if k&m==k] for m in M]
V=tuple(0 if not m else 2 if m.bit_count()==1 else
        3 if m.bit_count()==2 and m!=12 else 4 for m in M)
U3=tuple(min(3,m.bit_count()) for m in M)
U2a=tuple(min(2,(m&13).bit_count()) for m in M)
U2b=tuple(min(2,(m&14).bit_count()) for m in M)
covers=(1,2,4,8,5,9,6,10,7,11,15)
weights=(4,3,2,2)+(1,)*11
gens=(V,U3,U2a,U2b)+tuple(tuple(int(bool(S&m)) for m in M) for S in covers)
perms=[]
for sw1,sw2 in product(range(2),repeat=2):
    perm=(1<<sw1,1<<(1-sw1),1<<(2+sw2),1<<(3-sw2))
    pm=[sum(perm[i] for i in ids[m]) for m in M]
    perms.append((0,1,2+sw1,3-sw1)+tuple(4+covers.index(pm[s]) for s in covers))

def weighted(L,i=0):
    if i==len(weights)-1:
        yield (L,)
    else:
        w=weights[i]
        for j in range(L//w+1):
            for t in weighted(L-j*w,i+1):
                yield (j,)+t

def build(z):
    return tuple(V[m]+sum(v*G[m] for G,v in zip(gens,z) if v) for m in M)

def canonical(z):
    return all(z<=tuple(z[i] for i in p) for p in perms[1:])

def invert(f):
    # Check bijectivity and the identification of every slack.
    w=[0]*16
    for s in range(1,16):
        w[s]=f[15]-f[15^s]-sum(w[k] for k in sub[s])
    p=w[3]; A=-w[13]; B=-w[14]; g=A+B-p-w[12]
    return (g-1,p,A-p-g,B-p-g,w[1],w[2],w[4],w[8],
            w[5]-A,w[9]-A,w[6]-B,w[10]-B,w[7]+p,w[11]+p,w[15]-p-g)

def tensor_gamma(f):
    # Each entry is an entire gamma polynomial packed at a power of two.
    # First use prod binom(n_i,e_i), then shift to prod binom(n_i-f_i,e_i).
    r=f[15]
    c=tuple(f[b] for b in bits)
    sh=3+sum(c)+r*(2*sum(c)).bit_length()
    B=1<<sh
    u=[1,1]
    for i in range(2,r+1):
        u.append(u[-1]-B*u[-2])
    Q={}
    for I in M:
        geom=[]
        for K in sub[I]:
            D=I^K
            shape=tuple(f[K|bits[i]]-f[K] for i in ids[D])
            if not min(shape): continue
            t=np.indices(shape,dtype=np.int16).reshape(len(shape),-1)
            ok=np.ones(t.shape[1],dtype=bool)
            for J in sub[D]+[D]:
                if J.bit_count()>=2:
                    rows=[j for j,i in enumerate(ids[D]) if bits[i]&J]
                    ok &= t[rows].sum(axis=0)<f[K|J]-f[K]
            if ok.any():
                t=t[:,ok]
                deg=t.sum(axis=0)
                axes=tuple(ids[I].index(i) for i in ids[K]+ids[D])
                target=(slice(None),)*len(ids[K])+tuple(t)
                geom.append((K,axes,target,deg,int(deg.max())))
        shape=tuple(c[i] for i in ids[I])
        for j in range(r-f[I]+1):
            h=f[I]+j
            if h==0:
                Q[I,j]=np.ones((),dtype=object)
                continue
            out=np.zeros(shape,dtype=object)
            for v in range(j):
                d=j-v
                out+=((-1)**(d+1)*u[d]*comb(j,v))*Q[I,v]
            for K,axes,target,deg,mx in geom:
                stk=[]
                for k in range(mx+1):
                    d0=h-f[K]-k
                    val=sum(((-1)**(d0-v+1)*u[d0-v-int(I==15)]*comb(j,v))*Q[K,k+v]
                            for v in range(j+1))
                    stk.append(val)
                view=out.transpose(axes)
                view[target]+=np.stack(stk,axis=-1)[...,deg]
            Q[I,j]=out
    out=Q[15,0]
    for i,cap in enumerate(c):
        shift=np.array([[comb(cap,t-e) if e<=t else 0 for t in range(cap)]
                        for e in range(cap)],dtype=object)
        out=np.moveaxis(np.tensordot(shift,out,axes=(1,i)),0,i)
    return out,sh

def unpack(v,sh,d):
    B=1<<sh
    g=[]
    for _ in range(d+1):
        z=((int(v)+(B>>1))&(B-1))-(B>>1)
        g.append(z)
        v=(v-z)>>sh
    assert v==0
    return tuple(g)

seps={
    9:['1/32','1/4','1'],10:['1/32','1/8','1'],
    11:['1/64','1/8','1/2','1'],12:['1/128','1/16','1/4','1'],
    13:['1/128','1/32','1/8','1/2','1'],
    14:['1/256','1/32','1/8','1/2','1'],
    15:['1/512','1/64','1/16','1/4','1','2'],
    16:['1/512','1/64','1/16','1/8','1/2','1'],
    17:['1/1024','1/128','1/32','1/8','1/4','1','2'],
    18:['1/1024','1/128','1/32','1/16','1/4','1/2','1']}
def sign_vectors(r):
    d=(r-1)//2
    vec=[(1,)+(0,)*d]
    for j,z in enumerate(map(Fraction,seps[r]),1):
        vec.append(tuple((-1)**j*(-z.numerator)**i*z.denominator**(d-i) for i in range(d+1)))
    return vec+[(0,)*d+(1,)]

def check(f):
    r=f[15]; d=(r-1)//2
    out,sh=tensor_gamma(f)
    vec=sign_vectors(r)
    seen=set()
    for i,v in enumerate(out.flat):
        if not v or v in seen:
            continue
        seen.add(v)
        g=unpack(v,sh,d)
        for j,u in enumerate(vec):
            w=sum(a*b for a,b in zip(u,g))
            if w<0 or (i==0 and not w):
                return len(seen),(tuple(map(int,np.unravel_index(i,out.shape))),j,g)
    assert out.flat[0]
    return len(seen),None

start=monotonic()
seed=tuple(2*z+int(bool(m)) for m,z in enumerate(V))
arr,sh=tensor_gamma(seed)
assert unpack(arr.flat[0],sh,4)==(73737,22910747,390542866,890047239,164835801)
print('seed shifted-Newton support',np.count_nonzero(arr),'of',arr.size,
      'coefficient sign check',check(seed),flush=True)

# First check infinite block-size ranges at all requested ranks on asymmetric
# profiles known to keep distinct pair constraints after contracting a block.
for r in range(9,19):
    a=(r-4)//4
    f=tuple(a*V[m]+sum(bool(m&s) for s in (6,10,4,8))
            +(r-4*a-4)*int(bool(m)) for m in M)
    z=invert(f)
    assert min(z)>=0 and build(z)==f
    total,fail=check(f)
    print('directed',r,'distinct nonzero Newton polynomials',total,'failure',fail,flush=True)

# Exhaustive in increasing rank; a time cutoff is not an exclusion.
for r in range(9,13):
    good=bad=classes=labelled=0
    first=None
    for z in weighted(r-4):
        if not canonical(z): continue
        if monotonic()-start>235:
            print('PARTIAL',r,'classes',classes,'labelled',labelled,
                  'passed',good,'missed common separator',bad,'first miss',first,flush=True)
            raise SystemExit
        f=build(z)
        assert invert(f)==z and f[15]==r
        total,fail=check(f)
        classes+=1
        labelled+=len({tuple(z[i] for i in p) for p in perms})
        if fail is None: good+=1
        else:
            bad+=1
            if first is None: first=(f,fail)
    print('EXHAUSTIVE',r,'classes',classes,'labelled',labelled,'passed',good,
          'missed common separator',bad,'first miss',first,
          'elapsed',round(monotonic()-start,1),flush=True)
```
