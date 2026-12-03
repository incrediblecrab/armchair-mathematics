```python
from math import comb, gcd
from fractions import Fraction as Q
from functools import lru_cache
from collections import defaultdict, Counter

# Test the curvature hypothesis after a suffix of singleton insertions.
# A certificate for a fixed suffix length works for EVERY longer suffix:
# absorb the extra singletons into the arbitrary prefix.
D = 10
LM = 2*(D+2)
lengths = (32, 64, 96, 128, 192)

def B(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def prim(v):
    g=gcd(*v)
    return tuple(x//g for x in v) if g else tuple(v)

@lru_cache(None)
def basis(d):
    return tuple(tuple(sum((-1)**(j-k)*B(j,k)*B(d-j,h-k) for k in range(j+1))
                       for h in range(d+1)) for j in range(d+1))

def cur(a,b):
    return tuple(4*(((h+1)*(h+2)*a[h+2] if h+2<len(a) else 0)
                    -(h+b)**2*x) for h,x in enumerate(a))

def val(a,s):
    m,n=s.numerator,s.denominator
    x,g=a[-1],1
    for v in a[-2::-1]:
        g*=n; x=m*x+g*v
    return x

@lru_cache(None)
def model_roots(d,b):
    row=[B(2*(d+b),2*j+b) for j in range(d+1)]
    a=[sum(x*y for x,y in zip(row,col)) for col in zip(*basis(d))]
    grid=[Q(j,512) for j in range(-512,513)]
    vals=[val(a,s) for s in grid]
    cuts=[l if x==0 else (l+r)/2 for l,r,x,y in
          zip(grid,grid[1:],vals,vals[1:]) if x==0 or x*y<0]
    assert len(cuts)==d
    return cuts

@lru_cache(None)
def mesh(d,b):
    A,K=model_roots(d,b),model_roots(d+1,b)
    pts=[Q(-1)]
    for j in range(d):
        assert K[j]<A[j]<K[j+1]
        pts += [(K[j]+A[j])/2,(A[j]+K[j+1])/2]
    return pts+[Q(1)]

@lru_cache(None)
def ops(d,b):
    out=[]
    if d<=D:
        for j,s in enumerate(mesh(d,b)[1:-1],1):
            out.append((d,prim([(-1)**(d+j//2)*val(v,s) for v in basis(d)])))
    if d>=2:
        for j,s in enumerate(mesh(d-1,b)):
            orient=(-1)**(d+(j+1)//2)
            out.append((d-1,prim([orient*val(v,s) for v in basis(d)])))
            out.append((d-1,prim([-orient*val(cur(v,b),s) for v in basis(d)])))
    return out

@lru_cache(None)
def fourier(d,b):
    ell=2*(d+b)
    # 2^ell times coefficients in p=z+y and m=z-y.
    return tuple(tuple(sum((-1)**j*B(2*i+b,j)*B(ell-2*i-b,k-j)
                           for j in range(k+1)) for i in range(d+1))
                 for k in range(ell+1))

def evolve(a,b,c):
    S=b+c
    F={(b,c):1}
    save={}
    for t in range(lengths[-1]):
        G=defaultdict(int)
        for (y,z),w in F.items():
            x=a+t+S-y-z
            assert x>=0
            if x and y+z+2<=LM: G[y+1,z+1]+=x*w
            if y: G[y-1,z+1]+=y*w
            if z: G[y+1,z-1]+=z*w
        F=G
        if t+1 in lengths:
            beta=(b+t+1)%2
            save[t+1]={d:tuple(F.get((2*j+beta,2*(d-j)+beta),0)
                               for j in range(d+1)) for d in range(1,D+2)
                       if S<=2*(d+beta)}
    return save

def dot(a,b):
    return sum(x*y for x,y in zip(a,b))

def run():
    bad=Counter(); tested=Counter(); positive=Counter()
    fourmax=defaultdict(lambda:Q(0)); types=Counter()
    for S in range(0,LM+1,2):
        for b in range(S+1):
            c=S-b
            amin=int(S==0)
            umax=(LM-S)//2
            # At fixed output combined degree ell there have been exactly
            # u=(ell-S)/2 x-splits. Each contributes a linear factor in a;
            # the other transitions are independent of a. Hence degree <=u.
            samples=[evolve(a,b,c) for a in range(amin,amin+umax+2)]
            for k in lengths:
                beta=(b+k)%2
                for d in samples[0][k]:
                    ell=2*(d+beta); u=(ell-S)//2
                    seq=[sample[k][d] for sample in samples[:u+2]]
                    types[k]+=1
                    for j in range(u+1):
                        row=seq[0]
                        assert min(row)>=0 and sum(row)>0
                        fco=[dot(v,row) for v in fourier(d,beta)]
                        assert fco[0]==sum(row) and fco[-1]==(-1)**beta*fco[0]
                        err=Q(sum(abs(x) for x in fco[1:-1]),2*fco[0])
                        for anchor in (d-1,d):
                            if 1<=anchor<=D:
                                key=(k,anchor)
                                fourmax[key]=max(fourmax[key],err)
                        for anchor,op in ops(d,beta):
                            key=(k,anchor)
                            z=dot(op,row)
                            tested[key]+=1; positive[key]+=int(z>0)
                            if z<0 or (j==0 and z==0): bad[key]+=1
                        seq=[tuple(v-u for u,v in zip(x,y)) for x,y in zip(seq,seq[1:])]
                    assert not any(seq[0])
    for k in lengths:
        passing=[d for d in range(1,D+1) if not bad[k,d]]
        harmonic=[d for d in range(1,D+1) if
                  32*(2*(d+2))*fourmax[k,d]<1]
        n=sum(tested[k,d] for d in passing)
        pos=sum(positive[k,d] for d in passing)
        print("singleton suffix",k,"monomial-row types",types[k],
              "universal mesh-certified anchor degrees",passing,
              "signed differences nonnegative/strict",n,pos,
              "degrees also passing 1/(32L) Fourier error",harmonic,flush=True)
    # All higher-a values follow from Newton expansion in binom(a-amin,j).
    # All prefix sums follow by positivity. A tree with the least label as
    # the sole root child and all remaining labels as its children has S=2,
    # so both rows in a nonempty prefix have a contributing source type.

run()
```
