```python
from math import comb
from collections import defaultdict, Counter
from sympy import primerange
import numpy as np

def signed_row(d):
    c = 1
    for i in range(d + 1):
        yield -c if i & 1 else c
        c = c * (d-i) // (i+1)

# Independently check the 16 terminal completions at 8194, using Newton
# coefficients directly rather than the window representation used to find them.
n = 8194
w = 4096
alt = sum(1 << i for i in range(1, w, 2))
tails = [0, alt | (alt << 4099)]
newton = [[0]*4 for _ in range(16)]
for j in range(4):
    d = n-j
    row = list(signed_row(d))
    if d & 1:
        row = [-x for x in row]
    base = [sum(row[k] for k in range(d+1) if T >> k & 1) for T in tails]
    for a in range(2):
        for b in range(8):
            newton[8*a+b][j] = base[a] + sum(row[4096+i] for i in range(3) if b >> i & 1)
assert [i for i,v in enumerate(newton) if not any(v)] == [0]
p = next(int(p) for p in primerange(2, 1000)
         if all(any(x % p for x in v) for v in newton[1:]))
print("8194 direct Newton check: smallest prime separating all 15 nonzero completions:", p)
print("rows: outer type zero then alternating, center masks 0..7, columns n down to n-3:",
      [tuple(x % p for x in v) for v in newton])

# At the alternative sizes, count the 8192 shell's full weak-modulus join
# by GF(2) elimination. Fuse it with the next prime to retain all matches
# without explicitly storing billions of weak-shell survivors.
ns = (8240,8241,8246,8247,8248,8249,8250,8251)
P = set(map(int, primerange(2,max(ns)+2)))
H = {}
for p in P:
    h = p
    while h <= max(ns)-3:
        H[h] = p
        h *= p

E = 0x1000100010001
def pack(v):
    return sum(int(x) << (16*s) for s,x in enumerate(v))
def add(x,y,p):
    z=x+y
    return z-p*(((z+(32768-p)*E)>>15)&E)
def neg(x,p):
    return pack([(-(x >> (16*s) & 65535)) % p for s in range(4)])
def columns(n,h):
    r=n-3-h
    p=H[h]
    row=[x % p for x in signed_row(r)]
    return [pack([row[j-s] if 0<=j-s<=r else 0 for s in range(4)]) for j in range(r+4)]
def sig(mask,c,off,p):
    k=0
    while mask:
        u=mask&-mask
        k=add(k,c[off+u.bit_length()-1],p)
        mask^=u
    return k
def parent_offset(L,R,g,c,p):
    return add(sig(R,c,g,p),neg(sig(L,c,0,p),p),p)
def subs(c,p):
    z=np.empty(1<<len(c),dtype=np.uint64)
    z[0]=0
    t=1
    for v in c:
        a=z[:t]+np.uint64(v)
        z[t:t*2]=a-np.uint64(p)*(((a+np.uint64((32768-p)*E))>>np.uint64(15))&np.uint64(E))
        t*=2
    return z
def join(n,h,w,parents):
    p=H[h];W=n+1-h;g=W-w;c=columns(n,h)
    if g>20:
        return None,("gap",g)
    groups=defaultdict(list)
    for L,R in parents:
        groups[parent_offset(L,R,g,c,p)].append((L,R))
    if len(groups)*(1<<g)>9_000_000:
        return None,("probes",len(groups)*(1<<g))
    a=subs(c[w:],p);b=subs(c[:g],p)
    order=np.argsort(a);a=a[order]
    out=[]
    for d,ps in groups.items():
        z=b+np.uint64(d)
        q=z-np.uint64(p)*(((z+np.uint64((32768-p)*E))>>np.uint64(15))&np.uint64(E))
        lo=np.searchsorted(a,q)
        ix=np.flatnonzero(a[np.minimum(lo,len(a)-1)]==q)
        hi=np.searchsorted(a,q[ix],side="right")
        if len(out)+int(np.sum(hi-lo[ix]))*len(ps)>200000:
            return None,("output cap",200000)
        for k,last in zip(ix.tolist(),hi.tolist()):
            for u in range(int(lo[k]),last):
                bm=int(order[u])<<w
                out.extend((L|bm,(R<<g)|k) for L,R in ps)
    return out,None

for n in ns:
    assert not P.intersection(range(n-2,n+2))
    shells=sorted((h for h in H if n<2*h and h<=n-3),reverse=True)
    parents=[(0,0),(0,1)];w=1
    for h in shells:
        if h==8192:break
        parents,err=join(n,h,w,parents)
        assert err is None and (0,0) in parents
        w=n+1-h
    W=n+1-8192; g=W-w
    c=columns(n,8192)
    def bits(v):return sum(((v>>(16*s))&1)<<s for s in range(4))
    span={0}
    for v in c[w:]+c[:g]:
        col=bits(v)
        span |= {x^col for x in span}
    rank=len(span).bit_length()-1
    weak_count=sum(1<<(2*g-rank) for L,R in parents
                   if bits(parent_offset(L,R,g,c,2)) in span)
    # Right endpoint masks are in increasing physical index order.
    def weak(L,R):
        return sig(L&((1<<W)-1),c,0,2)==sig(R>>1,c,0,2)
    parents,err=join(n,8191,w,parents)
    assert err is None
    prime_count=len(parents)
    parents=[(L,R) for L,R in parents if weak(L,R)]
    w=W+1
    sizes=[(8191,len(parents))]
    for h in shells[shells.index(8191)+1:]:
        new,err=join(n,h,w,parents)
        if err is not None:break
        parents=new;w=n+1-h
        assert (0,0) in parents
        sizes.append((h,len(parents)))
    print("n",n,"8192 GF2 rank",rank,"full weak matches",weak_count,
          "8191 matches before weak filter",prime_count,"completed",sizes,
          "blocked",h,err,"center",n+1-2*w,flush=True)
```
