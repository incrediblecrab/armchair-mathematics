```python
from collections import Counter
from fractions import Fraction
from math import comb, lcm
from time import monotonic
import numpy as np

start = monotonic()
w = 11
n = 1 << w
parts = [tuple(j for j in range(w,0,-1) if z & (1 << (j-1))) for z in range(n)]
rows = np.array([p+(0,)*(w-len(p)) for p in parts], dtype=np.int16)
sizes = rows.sum(axis=1)
bits = np.array([0]+[1<<i for i in range(w)], dtype=np.int64)
D = lcm(*range(1,1+w*(w+1)//2))
weights = {m:tuple(D//(m*comb(m-1,j)) for j in range(m))
           for m in range(1,1+w*(w+1)//2)}
assert all(d*m*comb(m-1,j)==D for m,W in weights.items() for j,d in enumerate(W))
stats = Counter()
minL = maxdeg = None
ties = []
negative_case = None

def edges(R, keys, first, h):
    E = []
    for i in range(first,h):
        a = R[:,i]
        tail = R[:,i+1] if i+1<h else 0
        hi = np.flatnonzero((a>0) & ((tail==0) | (tail<a-1)))
        k = keys[hi]-bits[a[hi]]+bits[a[hi]-1]
        lo = keys.searchsorted(k)
        assert np.array_equal(keys[lo],k)
        if first:
            groups = [(lo[a[hi]==j],hi[a[hi]==j]) for j in np.unique(a[hi])]
            E.extend(groups)
        else:
            E.append((lo,hi))
    return E

def reduce_basis(C):
    if not any(C):
        return (0,)
    while len(C)>1:
        Q = [C[0]]
        for x in C[1:-1]:
            Q.append(x-Q[-1])
        if Q[-1]!=C[-1]:
            break
        C = Q
    return tuple(C)

def negative_point(C):
    import sympy as sp
    j = next(i for i,c in enumerate(C) if c)
    P = sp.Poly.from_list(C[j:][::-1],sp.Symbol('y'),domain=sp.ZZ)
    eps = sp.Rational(1,8)
    while True:
        roots = [iv for iv,_ in P.intervals(inf=0,eps=eps)]
        if (not roots or (roots[0][0]>0 and
                all(a[1]<b[0] for a,b in zip(roots,roots[1:])))):
            break
        eps /= 4
    left = sp.Integer(0)
    for lo,hi in roots+[(None,None)]:
        y = left+1 if lo is None else (left+lo)/2
        if P.eval(y)<0:
            return Fraction(int(y.p),int(y.p+y.q))
        left = hi
    return None

def batch(top):
    global minL,maxdeg,ties,negative_case
    T = parts[top]
    h,mx = len(T),int(sizes[top])
    keys = np.flatnonzero(np.all(rows<=rows[top],axis=1))
    cut = int(keys.searchsorted(n//2))
    ka,kb = keys[:cut],keys[cut:]
    ra,rb = rows[ka],rows[kb]
    A,B = edges(ra,ka,0,h),edges(rb,kb,1,h)
    dest = bits[np.minimum(rb,w-1-np.arange(w))].sum(axis=1)
    proj = ka.searchsorted(dest)
    assert np.array_equal(ka[proj],dest)
    nb = ((len(keys)*(2*mx+2)**(mx+2)).bit_length()+9)//8
    s,q = 8*nb,1<<(8*nb)
    b = np.zeros(len(kb),dtype=object)
    b[-1] = 1
    hist = []
    for k in range(mx):
        hist.append(b.copy())
        if k+1<mx:
            for lo,hi in reversed(B):
                b[lo] += b[hi]
    v = np.zeros(cut,dtype=object)
    for k in reversed(range(mx)):
        if k+1<mx:
            for lo,hi in A:
                v[lo] -= v[hi]
            v = -(v << s)
        np.add.at(v,proj,hist.pop())
    valid = (np.all(ra[:,:h]<rows[top,:h],axis=1)
             & np.all(ra[:,:h-1]<=rows[top,1:h],axis=1))
    params,cache = {},{}
    for t in np.flatnonzero(valid):
        key = int(ka[t])
        m = mx-int(sizes[key])
        if m not in params:
            mask = (1<<(s*m))-1
            params[m] = mask,(mask//(q-1))*(q//2),pow(q+1,m,mask+1)
        mask,bias,mult = params[m]
        packed = (((int(v[t]) & mask)*mult)+bias)&mask
        ck = m,packed
        if ck not in cache:
            raw = packed.to_bytes(m*nb,'little')
            C = [int.from_bytes(raw[i:i+nb],'little')-q//2 for i in range(0,len(raw),nb)]
            val = sum(c*z for c,z in zip(C,weights[m]))
            cache[ck] = reduce_basis(C),val
        C,val = cache[ck]
        stats['cores'] += 1
        stats['height_one_right_column'] += int(len(T)==1 or T[1]<w-1)
        stats['actual_degree_entries'] += len(C)
        stats['nonzero_actual_entries'] += sum(bool(c) for c in C)
        if min(C)<0:
            stats['negative_actual_basis'] += 1
            x = negative_point(C)
            if x is not None:
                negative_case = T,parts[key],C,x
                return
        elif any(C):
            stats['nonzero_nonnegative_basis'] += 1
        else:
            stats['zero_kernels'] += 1
        if minL is None or val<minL:
            minL,ties = val,[(T,parts[key])]
        elif val==minL:
            ties.append((T,parts[key]))
        if maxdeg is None or len(C)-1>maxdeg[0]:
            maxdeg = len(C)-1,T,parts[key],[(j,c) for j,c in enumerate(C) if c]
        if top==n-1 and not key:
            print("full staircase independent benchmark",
                  Fraction(val,D),flush=True)
            assert Fraction(val,D)==Fraction(256,969969)
    stats['complete_outer_partitions'] += 1

for top in range(n//2,n):
    if monotonic()-start>252:
        print("first unprocessed outer mask",top,flush=True)
        break
    batch(top)
    if negative_case:
        break
    if (top+1)%256==0:
        print("last outer mask",top,"tested cores",stats['cores'],flush=True)
print("width",w,"counts",dict(stats))
print("minimum integral",Fraction(minL,D),"multiplicity",len(ties),"examples",ties[:3])
print("maximum degree and actual basis",maxdeg)
if negative_case:
    T,M,C,x = negative_case
    d = len(C)-1
    print("NEGATIVE",T,M,C,x,sum(c*x**j*(1-x)**(d-j) for j,c in enumerate(C)))
    from math import prod
    scale = 1
    while True:
        p,r = scale*x.numerator,scale*(x.denominator-x.numerator)
        num = sum(c*prod(range(p+1,p+j+1))*prod(range(r+1,r+d-j+1))
                  for j,c in enumerate(C) if c)
        if num<0:
            W = T[0]+p
            print("negative scaled beta moment",num,"p,r",p,r,
                  "outer",tuple(range(W+r,W-1,-1))+T[1:],
                  "inner",tuple(range(W+r-1,W-1,-1))+M,flush=True)
            break
        scale *= 2
```
