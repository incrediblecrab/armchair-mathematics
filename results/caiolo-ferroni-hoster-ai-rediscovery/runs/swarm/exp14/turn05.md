```python
from collections import Counter
from itertools import combinations
from math import comb, factorial
from time import monotonic

start = monotonic()
p, q = (0, 1), (2, 3)
edges = [e for e in combinations(range(5), 2) if e not in (p, q)] + [p, q]
cols = [31 ^ (1 << u) ^ (1 << v) for u, v in edges]

def rank(mask):
    piv = [0]*5
    for j, v in enumerate(cols):
        if mask >> j & 1:
            while v:
                k = v.bit_length()-1
                if not piv[k]:
                    piv[k] = v
                    break
                v ^= piv[k]
    return sum(map(bool, piv))

rk = [rank(m) for m in range(1024)]
def state(s, i, j):
    m = s | (256 if i else 0) | (512 if j else 0)
    singles = s | (256 if i == 1 else 0) | (512 if j == 1 else 0)
    ok = all(rk[m] == rk[m^(1<<k)] for k in range(10) if singles>>k&1)
    return (True, s.bit_count()-rk[m]) if ok else (False, 0)

ix, classes, children, states = {}, {}, [], []
for s in sorted(range(256), key=int.bit_count):
    if not state(s,2,2)[0]:
        continue
    ch = tuple(sorted(Counter(ix[t] for t in ix if (s&t)==t).items()))
    st = tuple(state(s,i,j) for i in range(3) for j in range(3))
    if (st,ch) not in classes:
        classes[st,ch] = len(states)
        states.append(st)
        children.append(ch)
    ix[s] = classes[st,ch]
N = len(states)
types = list(zip(*states))
assert N == 21 and rk[-1] == 5

def polynomials(T, bmax, first):
    n = T+8
    W = (2*n+factorial(n).bit_length()+11)//8
    bn = [[comb(i,k) for k in range(i+1)] for i in range(n+1)]

    def digits(v, length):
        buf = v.to_bytes(W*length, "little", signed=True)
        ans, carry = [], 0
        for i in range(0,len(buf),W):
            d = int.from_bytes(buf[i:i+W],"little",signed=True)
            ans.append(d+carry)
            carry = int(d < 0)
        return ans

    def signed_H(u, r):
        cs = digits(u,r+1)
        h, acc = [], 0
        sign = -1 if r%2 else 1
        for k in range((r+1)//2):
            acc += cs[r-k]-cs[k]
            h.append((sign*acc).to_bytes(W,"little"))
        h += h[::-1] if r%2==0 else h[-2::-1]
        return sign*int.from_bytes(b"".join(h),"little")

    def add(dst,src,w):
        for k,v in enumerate(src):
            dst[k] += w*v

    hist, res = [], {}
    for b in range(bmax+1):
        row, zrow = [], []
        for a in range(T-b+1):
            pa, pb = [0]*N, [0]*N
            for l in range(b):
                add(pb,hist[l][a],bn[b][l])
            for k in range(a):
                add(pa,zrow[k],bn[a][k])
            hs, zs = [], []
            for j,(ok,off) in enumerate(types[3*min(2,a)+min(2,b)]):
                u = sum(w*hs[h] for h,w in children[j])
                r = off+a+b
                v = (1 if r==0 else signed_H(pa[j]+pb[j]+u,r)) if ok else 0
                hs.append(v)
                zs.append(u+v)
            zrow.append(zs)
            row.append([u+v for u,v in zip(pa,zs)])
            if a>=b>=1 and (a+b>=first or (a+b==8 and b==4)):
                r = a+b+3
                h = digits((-1)**r*hs[ix[255]],r)
                d = r-1
                g = []
                for k in range(d//2+1):
                    g.append(h[k]-sum(c*bn[d-2*j][k-j] for j,c in enumerate(g)))
                assert h==h[::-1] and min(g)>0
                assert g[0]==17*a*b+14*(a+b)+6
                res[a,b] = g
        for old in hist:
            del old[T-b+1:]
        hist.append(row)
    assert res[4,4]==[390,428430,20253065,152253046,210486663,27481417]
    return res

def sign_at(g,p,k):
    v,shift = g[-1],0
    for c in g[-2::-1]:
        shift += k
        v = (c<<shift)-p*v
    return (v>0)-(v<0)

def grid(t,level):
    for e in range(-t-10,23):
        for s in range(1<<level,2<<level):
            k = max(0,level-e)
            p = s<<max(0,e-level)
            j = min(k,(p&-p).bit_length()-1)
            yield p>>j,k-j

def brackets(g,t):
    for level in (2,4,6,8):
        out = []
        lastp,lastk,lasts = 0,0,1
        for p,k in grid(t,level):
            s = sign_at(g,p,k)
            if not s:
                continue
            if s != lasts:
                K = max(k,lastk)
                lo,hi = lastp<<(K-lastk),p<<(K-k)
                for _ in range(16):
                    mid = lo+hi
                    K += 1
                    lo,hi = 2*lo,2*hi
                    z = sign_at(g,mid,K)
                    if z==lasts:
                        lo = mid
                    elif z==-lasts:
                        hi = mid
                    else:
                        lo=hi=mid
                        break
                out.append((lo,hi,K))
            if len(out)==len(g)-1:
                return out
            lastp,lastk,lasts = p,k,s
    raise ArithmeticError(("bracketing",t))

E = {1:[1]}
for m in range(2,228):
    prev = E[m-1]
    E[m] = [(j+1)*(prev[j] if j<len(prev) else 0)
            + ((2*m-4*j)*prev[j-1] if j else 0) for j in range((m-1)//2+1)]

def nearest(g,t,first):
    # Bound 2^t times the magnitude of the gamma zero nearest zero,
    # returning integer endpoints in units of 2^-18.
    p,_,k = first
    K = t+18
    lo,hi = 0, ((p<<K)+(1<<k)-1)>>k
    assert sign_at(g,hi,K)<0
    while hi-lo>1:
        mid = (hi+lo)//2
        z = sign_at(g,mid,K)
        if z>0:
            lo = mid
        elif z<0:
            hi = mid
        else:
            return mid,mid
    return lo,hi

for T,bmax,first in [(120,60,101),(224,4,121)]:
    result = polynomials(T,bmax,first)
    print("assembled",first,T,"max b",bmax,"elapsed",round(monotonic()-start,1),flush=True)
    count = 0
    for t in range(first,T+1):
        br = brackets(E[t+2],t)
        m = min(t//2,bmax)
        for b in dict.fromkeys([m,1]+list(range(2,m+1))):
            a = t-b
            g = result[a,b]
            for j,(lo,hi,k) in enumerate(br,1):
                required = (-1)**j
                if sign_at(g,lo,k)!=required or sign_at(g,hi,k)!=required:
                    print("Eulerian bracket miss",a,b,j,"gamma ascending",g,flush=True)
                    raise SystemExit
            count += 1
        if t in (120,160,200,224):
            print("total",t,"gamma degree",(t+2)//2,
                  "(b, gamma0, scaled nearest bracket numerator)",
                  [(b,result[t-b,b][0],nearest(result[t-b,b],t,br[0])) for b in (1,m)],
                  flush=True)
    print("all",count,"new splits strictly Eulerian-interlaced; elapsed",round(monotonic()-start,1),flush=True)
    del result
```
