```python
from pathlib import Path
import tempfile, sys

work = Path(tempfile.mkdtemp(prefix="macdonald_chambers_", dir=".")).resolve()
print("Work directory:", work, flush=True)
(work / "pieri.py").write_text(r'''
from collections import Counter
from functools import cache
from itertools import zip_longest, accumulate
from fractions import Fraction
from math import prod, comb
from pathlib import Path
import numpy as np

ROOT = Path(__file__).parent
LIMIT = (1 << 63) - 1

@cache
def parts(n, m=None):
    if n == 0:
        return ((),)
    m = n if m is None else min(n, m)
    return tuple((i,) + p for i in range(1, m+1) for p in parts(n-i, i))

@cache
def conj(p):
    return tuple(sum(x >= j for x in p) for j in range(1, max(p, default=0)+1))

def vert(p, w):
    return all(y-x in (0,1) for x,y in zip_longest(p,w,fillvalue=0))

def dom(w,p):
    return all(x >= y for x,y in zip_longest(accumulate(w),accumulate(p),fillvalue=sum(w)))

@cache
def hooks(p):
    return {(i,j):(x-j-1,conj(p)[j]-i-1)
            for i,x in enumerate(p) for j in range(x)}

@cache
def cfac(p):
    return Counter((a,l+1) for a,l in hooks(p).values())

def psip(p,w):
    # Macdonald VI (6.24): product of b_w(s)/b_p(s) on C minus R.
    rows = {i for i,(x,y) in enumerate(zip_longest(p,w,fillvalue=0)) if x!=y}
    cols = {j for j,(x,y) in enumerate(zip_longest(conj(p),conj(w),fillvalue=0)) if x!=y}
    f = Counter()
    for (i,j),(a,l) in hooks(p).items():
        if j in cols and i not in rows:
            A,L = hooks(w)[i,j]
            f.update([(A,L+1),(a+1,l)])
            f.subtract([(A+1,L),(a,l+1)])
    return f

@cache
def gauss(n,k):
    assert 0 <= k <= n
    if k in (0,n):
        return (1,)
    a,b = gauss(n-1,k),gauss(n-1,k-1)
    z = [0]*(k*(n-k)+1)
    for i,c in enumerate(a): z[i] += c
    for i,c in enumerate(b): z[n-k+i] += c
    return tuple(z)

def hlp(p,w):
    g = (1,)
    for j,y in enumerate(conj(w)):
        x = conj(p)[j] if j < len(conj(p)) else 0
        m = w.count(j+1)
        if x == y or y-x == m: continue
        b = gauss(m,y-x)
        z = [0]*(len(g)+len(b)-1)
        for i,c in enumerate(g):
            for h,d in enumerate(b): z[i+h] += c*d
        g = tuple(z)
    return g

def mag(V):
    return max(abs(int(V.min())),abs(int(V.max())))

def protect(V, factor):
    if V.dtype != object and mag(V)*factor > LIMIT:
        return V.astype(object)
    return V

def mul(V, ab):
    a,b = ab
    V = protect(V,2)
    m,Q,T = V.shape
    z = np.zeros((m,Q+a,T+b),dtype=V.dtype)
    z[:,:Q,:T] = V
    z[:,a:,b:] -= V
    return z

def div(V, ab):
    a,b = ab
    m,Q,T = V.shape
    assert (a or b) and Q>a and T>b
    last = min(([((Q-1)//a)] if a else []) + ([((T-1)//b)] if b else []))
    z = protect(V,1 << last.bit_length()).copy()
    s = 1
    while s <= last:
        i,j = a*s,b*s
        z[:,i:,j:] += z[:,:Q-i,:T-j]
        s *= 2
    assert not (a and z[:,Q-a:,:].any())
    assert not (b and z[:,:,T-b:].any())
    return z[:,:Q-a,:T-b].copy()

def sub(U,V):
    m,Q,T = U.shape
    _,S,H = V.shape
    big = U.dtype==object or V.dtype==object or mag(U)+mag(V)>LIMIT
    z = np.zeros((m,max(Q,S),max(T,H)),dtype=object if big else np.int64)
    z[:,:Q,:T] = U
    z[:,:S,:H] -= V
    return z

def elem(B,p,n):
    ps,ws = parts(sum(p)),parts(n)
    edges = [(i,j,hlp(s,w)) for i,s in enumerate(ps) for j,w in enumerate(ws) if vert(s,w)]
    W = protect(B[p],sum(sum(g) for _,_,g in edges))
    _,Q,T = W.shape
    Z = np.zeros((len(ws),Q,T+max(len(g)-1 for _,_,g in edges)),dtype=W.dtype)
    for i,j,g in edges:
        for h,c in enumerate(g):
            Z[j,:,h:h+T] += c*W[i]
    return Z

def trim(V):
    qi = np.flatnonzero(np.any(V!=0,axis=(0,2)))
    ti = np.flatnonzero(np.any(V!=0,axis=(0,1)))
    assert qi.size and ti.size
    V = V[:,:qi[-1]+1,:ti[-1]+1]
    if V.dtype==object:
        assert mag(V)<=LIMIT, "use arbitrary-precision serialization"
    return np.ascontiguousarray(V,dtype=np.int64)

def makerow(B,w):
    n = sum(w)
    p = tuple(x-1 for x in w if x>1)
    # e_r P_p has leading term P_w with coefficient 1, r = length(w).
    assert not +psip(p,w) and not +(-psip(p,w))
    f = cfac(w).copy()
    f.subtract(cfac(p))
    terms = [(elem(B,p,n),f)]
    for v in parts(n):
        if v==w or not vert(p,v): continue
        assert dom(w,v) and v in B
        g = psip(p,v)
        g.update(cfac(w))
        g.subtract(cfac(v))
        terms.append((B[v],g))
    den = Counter()
    for _,g in terms:
        for ab,j in g.items(): den[ab] = max(den[ab],-j)
    result = None
    for V,g in terms:
        f = g.copy()
        f.update(den)
        assert all(j>=0 for j in f.values())
        for ab in f.elements(): V = mul(V,ab)
        result = V if result is None else sub(result,V)
    for ab in den.elements(): result = div(result,ab)
    return trim(result)

def peval(M,q,t):
    v = 0
    for row in M[::-1]:
        a = 0
        for c in row[::-1]: a = a*t+int(c)
        v = q*v+a
    return v

def checksize(B,n):
    ps = parts(n)
    q,t,u = 2,3,3**n
    vals = []
    for p in ps:
        l = len(p)
        vals.append(Fraction(
            t**(sum(i*x for i,x in enumerate(p))-comb(l,2))*prod(t**i-u for i in range(l)),
            prod(1-t**i for m in Counter(p).values() for i in range(1,m+1))))
    strict = 0
    for wi,w in enumerate(ps):
        diag = np.ones((1,1,1),dtype=np.int64)
        for ab in cfac(w).elements(): diag = mul(diag,ab)
        M = B[w][wi]
        Q,T = diag.shape[1:]
        assert np.array_equal(M[:Q,:T],diag[0]) and not M[Q:,:].any() and not M[:,T:].any()
        v = 0
        for i,p in enumerate(ps):
            M = B[w][i]
            if not dom(w,p):
                assert not M.any()
            else:
                strict += (w!=p)
                v += peval(M,q,t)*vals[i]
        assert v == prod(t**i-q**j*u for i,j in hooks(w)), ("principal specialization", w)
    return strict

def load(n):
    with np.load(ROOT/f"B{n}.npz",allow_pickle=False) as data:
        return {p:data[f"v{i}"] for i,p in enumerate(parts(n))}

def build(nmax):
    B = {():np.ones((1,1,1),dtype=np.int64)}
    for n in range(1,nmax+1):
        path = ROOT/f"B{n}.npz"
        if path.exists():
            B.update(load(n))
            continue
        for w in parts(n): B[w] = makerow(B,w)
        strict = checksize(B,n)
        np.savez_compressed(path,**{f"v{i}":B[w] for i,w in enumerate(parts(n))})
        print("Exact Pieri rows:",n,len(parts(n)),"strict pairs:",strict,flush=True)
    return B

def coefficient(M,n,k,d):
    return sum(int(M[i,j])*comb(n-1+d-k*int(i)-int(j),n-1)
               for i,j in zip(*M.nonzero()) if k*int(i)+int(j)<=d)
''')
sys.path.insert(0,str(work))
import pieri
B = pieri.build(11)
w,p = (4,3,2,1),(3,2,2,2,1)
a = pieri.coefficient(B[w][pieri.parts(10).index(p)],10,1009,5045)
assert a == 9192832841873
print("Size-10 boundary reproduced:",a)
w,p = (5,3,2,1),(3,3,2,2,1)
M = B[w][pieri.parts(11).index(p)]
print("Size-11 checkpoint:",w,p,"L =",int(M.nonzero()[1].max()),
      "[t^(5*1009)]A =",pieri.coefficient(M,11,1009,5045),flush=True)
```
