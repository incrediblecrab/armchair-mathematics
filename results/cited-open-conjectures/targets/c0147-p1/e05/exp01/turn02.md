```python
from collections import Counter, defaultdict
from fractions import Fraction
from functools import cache
from itertools import permutations, product
from math import prod
from time import monotonic

def terms(L):
    out = defaultdict(Counter)
    for p in permutations(range(3)):
        sign = (-1)**sum(p[i] > p[j] for i in range(3) for j in range(i+1,3))
        ds = tuple(L[i]-i+p[i] for i in range(3))
        for a in product(*(range(d+1) for d in ds)):
            key = tuple(sorted((*a, *(d-x for d,x in zip(ds,a))), reverse=True))
            out[key][sum(a)] += sign
    return {k:v for k,v in out.items() if any(v.values())}

@cache
def cols(n,h,m):
    if not m:
        return ((),) if not n else ()
    return tuple((v,)+u for v in range((n+m-1)//m,min(n,h)+1)
                 for u in cols(n-v,v,m-1))

def cells(v):
    for j,height in enumerate(v):
        for i in range(height):
            yield i,j,sum(b>i for b in v[j+1:]),height-i-1

def heights_to_rows(v):
    return tuple(sum(b>i for b in v) for i in range(v[0]))

def run(r,off):
    start=monotonic()
    n=3*r
    L=(r+off,r,r-off)
    h=L[0]
    lam=heights_to_rows(L)
    shapes=cols(n,h,6)
    data={v:tuple(cells(v)) for v in shapes}
    D={v:sum(a+1+2*l for i,j,a,l in z) for v,z in data.items()}
    T=max(D.values())//2

    # Monomial positivity is a theorem (HHL). At q=1, the normalized
    # J_mu evaluated at 1^h equals prod(2*(h-i)+j), by principal
    # specialization. The alternant selects distinct exponent vectors,
    # so even the sum of absolute contributions to one Schur coefficient
    # is bounded by that evaluation. This does not assume Schur positivity.
    bound=max(prod(2*(h-i)+j for i,j,a,l in z) for z in data.values())
    stride=8*((bound.bit_length()+8)//8)
    base=1<<stride
    assert 2*bound<base
    mask=(1<<(stride*(T+1)))-1
    digitmask=base-1

    def apply(x,num,den):
        for e in num:
            if e<=T:
                x=(x-(x<<(stride*e)))&mask
        for e in den:
            while e<=T:
                x=(x+(x<<(stride*e)))&mask
                e*=2
        return x

    @cache
    def edges(u,d):
        # v/u vertical iff their column-height lists interlace.
        lo=u+(0,)
        caps=tuple(x-y for x,y in zip((h,)+u,lo))
        sums=[0]*(len(caps)+1)
        for j in reversed(range(len(caps))):
            sums[j]=sums[j+1]+caps[j]
        def extend(j,t,prefix):
            if j==len(caps):
                if not t:
                    yield prefix
                return
            for b in range(max(0,t-sums[j+1]),min(t,caps[j])+1):
                yield from extend(j+1,t-b,prefix+(lo[j]+b,))
        result=[]
        for v in extend(0,d,()):
            # Vertical Pieri: b_v/b_u on changed columns, unchanged rows.
            # b_mu(x)=(1-q^(A+1))/(1-q^A), A=arm+1+2*leg.
            ex=Counter()
            for c,old in enumerate(u):
                delta=v[c]-old
                if delta:
                    for j in range(c,len(u)):
                        for row in range(v[j+1]+1,u[j]+1):
                            oldA=j-c+1+2*(old-row)
                            newA=oldA+2*delta
                            ex[newA+1]+=1
                            ex[oldA]+=1
                            ex[newA]-=1
                            ex[oldA+1]-=1
            result.append((v,tuple(ex.elements()),tuple((-ex).elements())))
        return result

    det=terms(L)
    layer={key:{():sum(c<<(stride*d) for d,c in poly.items())&mask}
           for key,poly in det.items()}
    for stage in range(6):
        new=defaultdict(dict)
        while layer:
            key,states=layer.popitem()
            dst=new[key[1:]]
            for u,x in states.items():
                if x:
                    for v,num,den in edges(u,key[0]):
                        dst[v]=(dst.get(v,0)+apply(x,num,den))&mask
        layer=new
    values=layer[()]
    edges.cache_clear()

    positive=zero=negative=gaps=decreases=nonzero=0
    worst=None
    example=None
    principal=Fraction(0)
    for v,z in data.items():
        As=[a+1+2*l for i,j,a,l in z]
        ex=Counter(As)
        ex[1]-=n
        x=apply(values.get(v,0),tuple(ex.elements()),tuple((-ex).elements()))
        degree=D[v]
        first=[]
        for _ in range(degree//2+1):
            c=x&digitmask
            if 2*c>=base:
                c-=base
            assert abs(c)<=bound
            first.append(c)
            x=(x-c)>>stride
        full=first+(first[::-1] if degree%2 else first[-2::-1])
        assert len(full)==degree+1
        if heights_to_rows(v)==lam:
            diag=[1]
            for A in As:
                g=[0]*(len(diag)+A)
                for i,c in enumerate(diag):
                    for j in range(A+1):
                        g[i+j]+=c
                diag=g
            assert full==diag
        nz=[i for i,x in enumerate(full) if x]
        positive+=sum(x>0 for x in full)
        negative+=sum(x<0 for x in full)
        zero+=full.count(0)
        if not nz:
            continue
        nonzero+=1
        lo,hi=nz[0],nz[-1]
        gaps+=len(nz)!=hi-lo+1
        decreases+=any(b<a for a,b in zip(first,first[1:]))
        if min(full)<0 and worst is None:
            d=next(i for i,c in enumerate(full) if c<0)
            worst=(heights_to_rows(v),lam,2,d,full[d])
        if example is None or lo>example[0]:
            example=(lo,heights_to_rows(v),hi,first[lo:lo+4])
        # Independent check at q=2: Y=(1,4,...,4^(h-1)), so Y+2Y
        # consists of the first 2h consecutive powers of 2.
        ev=sum(c<<i for i,c in enumerate(full))
        principal+=Fraction(ev*prod((1<<(2*h+j))-(1<<(2*i)) for i,j,a,l in z),
                            prod(((1<<A)-1)*((1<<(A+1))-1) for A in As))
    z=tuple(cells(L))
    expected=Fraction((1<<sum(i for i,j,a,l in z))*
                      prod((1<<(2*h+j-i))-1 for i,j,a,l in z),
                      prod((1<<(a+l+1))-1 for i,j,a,l in z))
    assert principal==expected, (r,off,"principal specialization mismatch")
    print("r,offset",r,off,"products",len(det),"boxed sources",len(shapes),
          "nonzero",nonzero,"positive/zero/negative entries",(positive,zero,negative),
          "gapped/decreasing polynomials",(gaps,decreases),"negative hit",worst,
          "latest onset (degree,mu,end,initial coefficients)",example,
          "q=2 check OK","seconds",round(monotonic()-start,2),flush=True)

for r in range(6,13):
    for off in (0,1):
        run(r,off)
```
