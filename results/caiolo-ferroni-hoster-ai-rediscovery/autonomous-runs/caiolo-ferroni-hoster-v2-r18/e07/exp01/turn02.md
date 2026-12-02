```python
from functools import cache
from itertools import combinations, product
from collections import defaultdict
from math import comb, prod
from fractions import Fraction
import numpy as np

V = (7, 56, 9, 18, 36)
E = list(product(range(3), range(3), range(2), range(2), range(2)))
index = {e:i for i,e in enumerate(E)}
top = (6,31,0)

def bits(m):
    return [i for i in range(m.bit_length()) if m >> i & 1]

def subs(m):
    while m:
        yield m
        m = (m-1) & m

@cache
def gauss(q,d,k):
    return 1 if k in (0,d) else gauss(q,d-1,k-1)+q**k*gauss(q,d-1,k)

# Independent enumeration: actual RREF matrices, not formal secant counts.
@cache
def smalltables(q,d,k):
    full = (1 << d)-1
    if not k:
        return np.zeros((1,1 << d),np.int8)
    parts = []
    masks = np.arange(1 << d)
    dualpoints = [v for v in product(range(q),repeat=k) if next((x for x in v if x),0)==1]
    nullity = {(q**j-1)//(q-1):j for j in range(k+1)}
    lookup = np.full(len(dualpoints)+1,-50,np.int8)
    for count,j in nullity.items():
        lookup[count] = j
    for piv in combinations(range(d),k):
        free = [(i,j) for i in range(k) for j in range(piv[i]+1,d) if j not in piv]
        for start in range(0,q**len(free),2048):
            nums = np.arange(start,min(start+2048,q**len(free)))
            a = np.zeros((len(nums),k,d),np.int16)
            a[:,np.arange(k),piv] = 1
            for i,j in free:
                a[:,i,j] = nums % q
                nums = nums // q
            counts = np.zeros((len(a),1 << d),np.int16)
            row = np.arange(len(a))
            for v in dualpoints:
                code = ((np.asarray(v,dtype=np.int16) @ a % q != 0) @ (1 << np.arange(d)))
                counts[row,code] += 1
            for i in range(d):
                hi = masks[masks & (1 << i) != 0]
                counts[:,hi] += counts[:,hi ^ (1 << i)]
            nul = lookup[counts[:,full ^ masks]]
            assert nul.min() >= 0
            parts.append(k-nul)
    ans = np.concatenate(parts)
    assert len(ans) == gauss(q,d,k)
    return ans

@cache
def table(q,d,h):
    k = d-h
    if k <= h:
        return smalltables(q,d,k)
    full = (1 << d)-1
    return (np.array([m.bit_count()-h for m in range(1 << d)],np.int8)
            + smalltables(q,d,h)[:,full ^ np.arange(1 << d)])

edata = []
for e in E:
    active = sum(1 << i for i,v in enumerate(e) if v)
    edata.append((e,active,[(s,sum(e[i] for i in bits(s))) for s in subs(active)]))

@cache
def inventory(q,d,I):
    axes = sorted(set(j for i in bits(I) for j in bits(V[i])))
    assert len(axes) <= d
    u = [sum(1 << axes.index(j) for j in set(j for i in bits(s & I) for j in bits(V[i])))
         for s in range(32)]
    masks = sorted(set(u))
    col = [masks.index(a) for a in u]
    out = defaultdict(int)
    for h in range(d+1):
        patterns,nums = np.unique(table(q,d,h)[:,masks],axis=0,return_counts=True)
        for pattern,num in zip(patterns,nums):
            g = [int(pattern[c]) for c in col]
            J = sum(1 << i for i in bits(I) if not g[1 << i])
            for e,active,tests in edata:
                if not (active & ~(I ^ J)) and all(g[s]>v for s,v in tests):
                    out[h,J,e] += int(num)
    return tuple((h,J,e,w) for (h,J,e),w in out.items())

@cache
def edges(q,T):
    d,I,b = T
    out = []
    for h,J,e,w in inventory(q,d,I):
        for l in range(b+1):
            t = sum(e)+l
            p = d+b-h-t
            if p:
                assert p>0
                out.append(((h,J,t),p,e,w*comb(b,l)))
    return out

@cache
def shift(J,e):
    # A binomial factor can be introduced only when its support leaves I.
    src,dst = [],[]
    for i,f in enumerate(E):
        if all(not f[j] or J & (1 << j) for j in range(5)):
            assert all(not (x and y) for x,y in zip(e,f))
            src.append(i)
            dst.append(index[tuple(x+y for x,y in zip(e,f))])
    return np.array(src),np.array(dst)

@cache
def invert(q,T):
    # Full polynomial: no coefficient extraction until after inversion.
    a = np.zeros((len(E),7),dtype=object)
    if T[0]+T[2]==0:
        a[0,0]=1
        return a
    for low,p,e,w in edges(q,T):
        src,dst = shift(low[1],e)
        z = invert(q,low)[src] * (w if p%2 else -w)
        for j in range(p+int(T!=top)):
            a[dst,j:] += z[:,:7-j]
    return a

@cache
def flags(q,T):
    # Independently append the largest proper positive flat to each chain.
    a = np.zeros((len(E),32),dtype=object)
    a[0,0]=1
    for low,p,e,w in edges(q,T):
        j = low[0]+low[2]
        if j==0:
            continue
        src,dst = shift(low[1],e)
        mark = 1 << (j-1)
        a[dst,mark:2*mark] += w*flags(q,low)[src,:mark]
    return a

def evalvec(a,ns):
    return tuple(int(v) for v in np.array(
        [prod(comb(n,k) for n,k in zip(ns,e)) for e in E],dtype=object) @ a)

def differences(a):
    for axis,m in enumerate(a.shape):
        z = np.moveaxis(a,axis,0)
        M = np.array([[(-1)**(u-v)*comb(u,v) if v<=u else 0
                       for v in range(m)] for u in range(m)],dtype=object)
        a = np.moveaxis((M @ z.reshape(m,-1)).reshape(z.shape),0,axis)
    return a

for q in (2,3):
    H = invert(q,top)
    assert not np.any(H[:,6]) and np.array_equal(H[:,:6],H[:,5::-1])
    A = H[:,0]
    B = H[:,1]-5*A
    C = H[:,2]-10*A-3*B
    gamma = np.stack((A,B,C),axis=1)
    alpha = flags(q,top)
    beta = alpha.copy()
    for i in range(5):
        for s in range(32):
            if s & (1 << i):
                beta[:,s] -= beta[:,s^(1 << i)]
    byflags = np.zeros_like(gamma)
    for m in range(16):
        if not (m & (m << 1)):
            byflags[:,m.bit_count()] += beta[:,31^m]
    bad = np.argwhere(gamma!=byflags)
    print("q, disagreements among 216 exact Newton coefficients:",q,len(bad))
    if len(bad):
        i,j = bad[0]
        print("first disagreement: e, j, inversion, flags",E[i],j,gamma[i,j],byflags[i,j])
    for ns in [(0,0,0,0,0),(17,2,1,5,11),(1,4,0,16,256)]:
        abc = evalvec(gamma,ns)
        a,b,c = abc
        print("q,n, inversion ABC, flag ABC, D",q,ns,abc,evalvec(byflags,ns),b*b-4*a*c)
    assert not len(bad)
    shape = (5,5,3,3,3)
    D = np.empty(shape,dtype=object)
    BB = np.empty(shape,dtype=object)
    for ns in np.ndindex(*shape):
        a,b,c = evalvec(gamma,ns)
        BB[ns] = b*b
        D[ns] = b*b-4*a*c
    d,bb = differences(D),differences(BB)
    print("q, positive/zero/negative D coefficients:",q,
          *(int((z).sum()) for z in (d>0,d==0,d<0)))
    assert np.all(bb>=0) and np.all(d[bb==0]>=0)
    print("coefficientwise lower bound D/B^2:",
          min(Fraction(x,y) for x,y in zip(d.flat,bb.flat) if y))
```
