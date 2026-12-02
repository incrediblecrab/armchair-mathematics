```python
from functools import lru_cache
from itertools import product
from fractions import Fraction
from math import comb
from time import monotonic
import numpy as np

cache = lru_cache(None)
# Encode gamma coefficients, not x coefficients. The interpolation grid has
# fewer than 120 expanded elements: every gamma coefficient is bounded by
# the number of maximal flat flags, at most 120^13, by Theorem 4.9.
Y = 1 << 256
K = [1, 1]
for e in range(2, 14):
    K.append(K[-1] - Y*K[-2])
# K[e] encodes the gamma polynomial of 1+x+...+x^e.
N = [(-1)**(e+1)*v for e,v in enumerate(K)]
FB = [1]
for d in range(1,13):
    FB.append(sum(comb(d,j)*FB[j]*N[d-j] for j in range(d)))

@cache
def types(n):
    return tuple((i,j,n-i-j) for i in range(n+1) for j in range(n-i+1))
def extra(v): return v[1]+2*v[2]
def weight(v): return sum(v)+extra(v)
def subtract(c,v): return tuple(a-b for a,b in zip(c,v))
def mult(c,v): return comb(c[0],v[0])*comb(c[1],v[1])*comb(c[2],v[2])

@cache
def partial(a,b,c,f):
    if a: p,s,t = partial(a-1,b,c,f),2,0
    elif b: p,s,t = partial(a,b-1,c,f),3,3
    elif c: p,s,t = partial(a,b,c-1,f),3,0
    elif f: p,s,t = partial(a,b,c,f-1),1,0
    else: return (1,)
    z = [0]*min(13,len(p)+(2 if t else 1))
    for j,x in enumerate(p):
        z[j] += x
        if j+1<len(z): z[j+1] += s*x
        if t and j+2<len(z): z[j+2] += t*x
    return tuple(z)

@cache
def circ(q,b):
    r=q-1+b
    return (sum(comb(q,j)*comb(b,i)*FB[j+i]*N[r-j-i]
                for j in range(q-1) for i in range(b+1))
            +sum(comb(b,i)*circ(q,i)*N[b-i] for i in range(b)))

@cache
def baseF(k,c,b):
    r=min(k,sum(c))+extra(c)+b
    if sum(c)<=k: return FB[r]
    return sum(a*N[r-i] for i,a in enumerate(base_layers(k,c,b,r-1)))

def base_layers(k,c,b,lim):
    T=[0]*(lim+1)
    for j in range(k):
        for v in types(j):
            o=subtract(c,v)
            d=weight(v)
            if min(o)<0 or d>lim: continue
            count=mult(c,v)
            for i,p in enumerate(partial(o[1],o[2],0,b)[:lim-d+1]):
                T[d+i] += count*p*FB[d+i]
    for i2 in range(min(c[1],lim-k)+1):
        for i3 in range(min(c[2],(lim-k-i2)//2)+1):
            v=(c[0],i2,i3)
            if sum(v)<k: continue
            d=k+extra(v)
            count=mult(c,v)
            for i,p in enumerate(partial(0,0,c[2]-i3,b)[:lim-d+1]):
                T[d+i] += count*p*baseF(k,v,i)
    return T

@cache
def diffF(q,o,b):
    r=q+extra(o)+b
    return sum(a*N[r-i] for i,a in enumerate(diff_layers(q,o,b,r-1)))

@cache
def diff_layers(q,o,b,lim):
    T=[0]*(lim+1)
    if q-1>lim: return T
    for i,p in enumerate(partial(o[1],o[2],0,b)[:lim-q+2]):
        d=q-1+i
        T[d] += p*(circ(q,i)-q*FB[d])
    if not o[0] and q<=lim:
        for i,p in enumerate(partial(0,0,o[2],b)[:lim-q+1]):
            T[q+i] -= p*FB[q+i]
    for i2 in range(min(o[1],lim-q)+1):
        for i3 in range(min(o[2],(lim-q-i2)//2)+1):
            v=(o[0],i2,i3)
            if not any(v): continue
            d=q+extra(v)
            count=comb(o[1],i2)*comb(o[2],i3)
            for i,p in enumerate(partial(0,0,o[2]-i3,b)[:lim-d+1]):
                T[d+i] += count*p*diffF(q,v,i)
    return T

def finish(T,R):
    return sum(T[i]*(-1)**(R-i+1)*K[R-i-1] for i in range(R))
@cache
def base(k,c,R):
    return finish(base_layers(k,c,0,R-1),R)
@cache
def delta(q,o,R):
    return finish(diff_layers(q,o,0,R-1),R)
def correction(c,h,R):
    a,b,d=subtract(c,h)
    return delta(weight(h),(int(a>0),b,d),R)

raw={9:("-1/72","-1/6","-4/3"),
     10:("-1/140","-1/11","-1/2"),
     11:("-1/260","-1/19","-2/7","-2"),
     12:("-1/485","-1/30","-1/6","-4/5"),
     13:("-1/900","-1/48","-1/9","-5/12","-8/3")}
def unpack(z,R):
    out=[]
    for _ in range((R-1)//2+1):
        v=(z+Y//2)%Y-Y//2
        out.append(v)
        z=(z-v)//Y
    assert z==0
    return tuple(out)

@cache
def signature(z,R):
    g=unpack(z,R)
    d=len(g)-1
    out=[g[0]]
    for j,s in enumerate(raw[R],1):
        p,q=Fraction(s).as_integer_ratio()
        out.append((-1)**j*sum(a*p**i*q**(d-i) for i,a in enumerate(g)))
    return np.array(out+[g[-1]],dtype=object)

for k,R,hs,want in [
        (3,12,((1,1,1),(1,0,2)),(171,491865,41664991,541432524,1457692750,646407621)),
        (4,13,((1,1,2),(1,0,3)),(63,418350,60025961,1262698171,5887909787,5858034799,597712721))]:
    c=(1,1,4)
    assert unpack(base(k,c,R)+sum(correction(c,h,R) for h in hs),R)==want

def newton(A):
    # Tensor-product binomial coefficients about the cell's anchor.
    for ax in range(3):
        V=np.moveaxis(A,ax,0)
        if V.shape[0]==1: continue
        W=V.copy()
        for j in range(V.shape[0]):
            V[j]=W[0]
            if j+1<V.shape[0]: W=W[1:]-W[:-1]
    return A

def check(k,R,cutoffs):
    cells=entries=zeros=badcells=bads=0
    examples=[]
    for anchor in product(*(range(v+1) for v in cutoffs)):
        # Each coordinate below its cutoff is fixed; at cutoff it is unbounded.
        if sum(anchor)<=k or k+extra(anchor)<R: continue
        degrees=(k-1,R-1,R-1)
        shape=tuple(1+(d if a==v else 0) for d,a,v in zip(degrees,anchor,cutoffs))
        blocks=[h for h in types(k) if min(subtract(anchor,h))>=0]
        faces=[(f,[h for h in blocks if min(subtract(h,f))>=0]) for f in types(k-1)]
        faces=[(f,hs) for f,hs in faces if hs]
        cols=1+sum(len(hs) for f,hs in faces)
        data=np.empty(shape+(cols,len(raw[R])+2),dtype=object)
        for u in np.ndindex(shape):
            c=tuple(a+i for a,i in zip(anchor,u))
            row=data[u]
            row[0]=k*signature(base(k,c,R),R)
            H={h:signature(correction(c,h,R),R) for h in blocks}
            j=1
            for f,hs in faces:
                m=mult(c,f)
                for h in hs:
                    row[j]=H[h]*m
                    j+=1
        data=newton(data)
        lo=data[...,0,:].copy()
        j=1
        for f,hs in faces:
            lo+=np.minimum(0,data[...,j:j+len(hs),:].min(axis=-2))
            j+=len(hs)
        bad=lo<0
        bad[0,0,0] |= lo[0,0,0]==0
        cells+=1
        entries+=lo.size
        zeros+=int((lo==0).sum())
        if bad.any():
            badcells+=1
            bads+=int(bad.sum())
            if len(examples)<3:
                u=tuple(map(int,np.argwhere(bad)[0]))
                examples.append((anchor,u,lo[u]))
    return cells,entries,zeros,badcells,bads,examples

# Polynomiality on these cells: a free length-one count exceeds k, so no
# single-block outside-singleton presence test or spanning test changes with a.
# Baseline nonspanning terms have degree at most k-1 in a and at most R-1
# in each other count. Spanning terms use all a singletons, choose i2,i3
# other full classes, and choose at most R-1-k-i2-2*i3 partial elements.
# The recursively evaluated lower interval is independent of the ambient
# counts of twos and threes, and still has degree at most k-1 in a.
# For each face f and extension h, mult(c,f)*Delta_h has degree at most
# k-1 in a and at most (k-1)+(R-weight(h)) <= R-1 in the others.
# Binomial terms choosing too many classes vanish at small integer counts.
start=monotonic()
tot=[0]*5
for k in (3,4):
    for R in range(9,14):
        result=check(k,R,(k+1,10,5))
        for i in range(5): tot[i]+=result[i]
        print("k,R",k,R,"cells, coefficients, zeros, failed cells, failed coefficients:",
              result[:5],"first failures:",result[-1], "sec",round(monotonic()-start,1),flush=True)
print("totals",tot,flush=True)
```
