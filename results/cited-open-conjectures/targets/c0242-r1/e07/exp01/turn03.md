```python
from math import comb
from fractions import Fraction
from time import monotonic
import shutil
import numpy as np
from sympy import primerange

n, m = 8241, 8238
e, c = 249, 4001
known = (set(range(e)) | set(range(n-e+1,n+1)) | set(range(c,n-c+1))
         | {1373*j+s for j in range(7) for s in range(4)})
states = [0]
start = monotonic()
print("compiler:", shutil.which("c++"), flush=True)

def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x -= b

unit = sum(1 << (16*j) for j in range(4))
H = np.uint64(unit << 15)
def pack(v, p):
    return sum((int(x)%p) << (16*s) for s,x in enumerate(v))

def extend(p, q):
    global states, e, c
    r = m-q*p
    cs = [1]
    z = 1
    for i in range(1,r+1):
        z = z*(r+1-i)//i
        cs.append(((-1 if i&1 else 1)*z)%p)
    a = {}
    for j in range(q+1):
        f = (-1)**j*comb(q,j)
        for i in range(r+4):
            a[j*p+i] = tuple(f*cs[i-s]%p if 0<=i-s<=r else 0 for s in range(4))
    free = sorted(a.keys()-known)
    left, right = free[:len(free)//2], free[len(free)//2:]
    K, P = np.uint64(unit*(32768-p)), np.uint64(p)
    def add(x,y):
        w = x+y
        return w - (((w+K)&H) >> np.uint64(15))*P
    def subs(cols):
        t = np.empty(1 << len(cols), dtype=np.uint64)
        t[0] = 0
        for j,k in enumerate(cols):
            b = 1 << j
            t[b:2*b] = add(t[:b],np.uint64(k))
        return t
    def residual(x):
        v = [0]*4
        for k in bits(x):
            if k in a:
                for s in range(4):
                    v[s] -= a[k][s]
        return pack(v,p)

    groups = {}
    for x in states:
        groups.setdefault(residual(x),[]).append(x)
    A = [pack(a[k],p) for k in left]
    B = [pack([-v for v in a[k]],p) for k in right]
    ans = []
    def match(ak, ai, bk, bi, xs):
        order = np.argsort(ak,kind="stable")
        sk = ak[order]
        idx = np.searchsorted(sk,bk)
        hits = np.flatnonzero((idx<len(sk)) & (sk[np.minimum(idx,len(sk)-1)]==bk))
        for i in hits:
            end = np.searchsorted(sk,bk[i],side="right")
            y = sum(1 << right[j] for j in bits(int(bi[i])))
            for t in order[idx[i]:end]:
                v = y | sum(1 << left[j] for j in bits(int(ai[t])))
                ans.extend(x|v for x in xs)

    if max(len(A),len(B))<=19:
        ak,bk = subs(A),subs(B)
        ai,bi = np.arange(len(ak)),np.arange(len(bk))
        for h,xs in groups.items():
            match(ak,ai,add(bk,np.uint64(h)),bi,xs)
    else:
        # Split each half again. Emit only pairs with high residue in [L,R).
        # The admissible low-quarter residues form one cyclic interval.
        def prep(cols):
            g = len(cols)//2
            low,high = subs(cols[:g]),subs(cols[g:])
            order = np.argsort(low >> np.uint64(48),kind="stable").astype(np.int32)
            low = low[order]
            bounds = np.searchsorted(low >> np.uint64(48),np.arange(p+1,dtype=np.uint64)).astype(np.int32)
            bins = np.concatenate((bounds[:-1],len(low)+bounds)).astype(np.int32)
            return low,order,bins,high,g
        def slab(tab,L,R,base):
            low,order,bins,high,g = tab
            high = add(high,np.uint64(base))
            u = (L-(high >> np.uint64(48)).astype(np.int32))%p
            a0,a1 = bins[u],bins[u+R-L]
            cnt = a1-a0
            h = np.repeat(np.arange(len(high),dtype=np.int32),cnt)
            idx = (np.arange(len(h),dtype=np.int32)
                   +(a1-np.cumsum(cnt,dtype=np.int32))[h]) & (len(low)-1)
            return add(high[h],low[idx]), (h << g)|order[idx]
        ta,tb = prep(A),prep(B)
        width = max(1,p*(1<<17)//(1<<max(len(A),len(B))))
        for L in range(0,p,width):
            R = min(p,L+width)
            ak,ai = slab(ta,L,R,0)
            if not len(ak):
                continue
            for h,xs in groups.items():
                bk,bi = slab(tb,L,R,h)
                match(ak,ai,bk,bi,xs)
    assert 0 in ans and len(set(ans))==len(ans)
    assert all(residual(x)==0 for x in ans)
    states = ans
    known.update(a)
    e = max(e,n-q*p+1)
    if q==2: c = min(c,p)
    print("q,p",q,p,"free",len(free),"e,c",e,c,"count",len(states),
          "elapsed",round(monotonic()-start,1),flush=True)

outer = list(reversed(list(map(int,primerange(6000,7993)))))
center = list(reversed(list(map(int,primerange(3050,4001)))))
while outer and center:
    T = c-1
    Q,U = Fraction(T,n-T+1),n-2*T
    tail = Q/(1-Q*Q) + Fraction(2,U)*Q*(1+Q*Q)/(1-Q*Q)**2
    if states==[0] and tail<1:
        print("linear dominance",T,U,tail)
        break
    choices = []
    for q,ls in ((1,outer),(2,center)):
        p = ls[0]
        d = max(0,n-q*p+1-e) + (max(0,c-p) if q==2 else 0)
        choices.append((d,q,p,ls))
    d,q,p,ls = min(choices,key=lambda a:a[:2])
    if (1<<d)*len(states) > (1<<29) or monotonic()-start>175:
        print("pause: alternatives", [a[:3] for a in choices],flush=True)
        break
    ls.pop(0)
    extend(p,q)
print("checkpoint e,c",e,c,"last processed outer,center",n+1-e,c,
      "next primes",outer[0],center[0],"count",len(states))
for x in states[:24]:
    print("ones",list(bits(x)))
```
