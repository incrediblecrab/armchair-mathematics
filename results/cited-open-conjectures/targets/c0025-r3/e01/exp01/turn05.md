```python
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import factorial, lcm, prod

cut = F(89, 325)

# If the degree is divisible by 3, an order-9 permutation with any
# fixed points has at least three. This needs no class-fusion data.
ly_odd_G, ly_odd_H, ly_order9_H = F(125, 256), F(63, 256), F(1, 18)
ly_lb = ly_odd_G - ly_odd_H + F(2, 3)*ly_order9_H
print("Ly degree:", (2**8*3**7*5**6*7*11*31*37*67)//factorial(11))
print("Ly order-9 certificate:", ly_lb, "margin:", ly_lb-cut)

G = 2**15*3**10*5**3*7**2*13*19*31
H = 512*factorial(9)//2
degree = G//H
print("Th order, stabilizer order, degree:", G, H, degree)

def parts(n, k):
    if not n:
        yield ()
    for i in range(1, min(n,k)+1):
        for a in parts(n-i,i):
            yield (i,)+a

def par(x): return x.bit_count() & 1
def mul(x,y): return x ^ y ^ (par((x>>4)&y&15)<<8)
def q(x): return par((x>>4)&x&15)
def lin(L,x):
    r = 0
    while x:
        b = x & -x
        r ^= L[b.bit_length()-1]
        x ^= b
    return r

V = [v for v in range(512) if not par(v)]
U, W = [], []
while len(V)>1:
    a = next(v for v in V if v and not v.bit_count()%4)
    b = next(v for v in V if not v.bit_count()%4 and par(v&a))
    U.append(a); W.append(b)
    V = [v for v in V if not par(v&a) and not par(v&b)]

def coords(v): return sum(par(v&w)<<i for i,w in enumerate(W+U))
def cliff(v,j):
    return sum(1<<(j^(1<<i)) for i in range(4)
               if v>>(i+4*int(bool(j&(1<<i)))) & 1)

adj = [[cliff(coords(3<<i),j) for j in range(16)] for i in range(8)]
half = [0,3,5,6,15,12,10,9]

def images(a,twist,spin):
    p = []
    for k in a:
        s = len(p)
        p += list(range(s+1,s+k))+[s]
    if twist:
        tau = [1,0,2,3,4,5,6,7,8]
        p = [tau[p[tau[j]]] for j in range(9)]
    if not spin:
        return [coords(sum(((v>>i)&1)<<p[i] for i in range(9))) for v in U+W]
    arr = list(range(9)); word = []
    for j,t in enumerate(p):
        k = arr.index(t)
        while k>j:
            arr[k],arr[k-1] = arr[k-1],arr[k]
            word.append(k-1); k -= 1
    cols = []
    for j in half:
        v = 1<<j
        for i in word: v = lin(adj[i],v)
        cols.append(sum(((v>>k)&1)<<i for i,k in enumerate(half)))
    return cols

def lifts(cols,m):
    assert all(q(lin(cols,v))==q(v) for v in range(256))
    au = [0]*512
    for v in range(1,256):
        b = 1<<(v.bit_length()-1)
        au[v] = mul(au[v^b],cols[b.bit_length()-1])
    au[256:] = [v^256 for v in au[:256]]
    w = 0
    for j in range(8):
        v = 1<<j
        for _ in range(m): v = au[v]
        assert v&255 == 1<<j
        w |= (v>>8)<<(j^4)
    assert au[w]==w
    opts = [Counter(),Counter()]
    odds = [0,0]
    for e in range(512):
        v=e; n=0
        for _ in range(m):
            n=mul(n,v); v=au[v]
        for t in (0,1):
            u = mul(n,w)^(t<<8)
            if u==256: opts[t][2*m] += 1
            if q(u): opts[t][4*m] += 1
            if not u and m%2: odds[t] += 1
    assert odds[0]==odds[1]
    return opts,odds[0]

for spin in (False,True):
    base = Counter(); choices = []; odd = Counter(); quotient_total = 0
    for a in parts(9,9):
        if (9-len(a))%2: continue
        split = len(set(a))==len(a) and all(k%2 for k in a)
        size = factorial(9)//prod(k**a.count(k)*factorial(a.count(k)) for k in set(a))
        for twist in range(1+split):
            h = size//(1+split); m = lcm(*a)
            quotient_total += h
            opts,n = lifts(images(a,twist,spin),m)
            if n: odd[m] += h*n
            c,d = [Counter({k:h*v for k,v in x.items()}) for x in opts]
            if c==d: base += c
            else: choices.append((c,d))
    assert 512*quotient_total==H
    candidates = []
    for bits in product(range(2),repeat=len(choices)):
        c = base.copy()
        for b,pair in zip(bits,choices): c += pair[b]
        candidates.append(c)

    def odd_G(c): return 1-F(sum(c.values()),H)
    def frobenius_ok(c,d):
        # d either a 2-power or divisible by the entire odd part of G
        n = 1 if d&(d-1)==0 else int(G*odd_G(c))
        return (n+degree*sum(v for k,v in c.items() if not d%k))%d==0

    fix_upper = F(0)
    for m,n in odd.items():
        f = degree if m==1 else 1
        for p in (3,5,7):
            if m>1 and degree%p==0:
                k=m
                while k%p==0: k//=p
                if k==1: f=p
        fix_upper += F(n,H*f)
    blind = min(map(odd_G,candidates))-fix_upper
    print("Th", "spin" if spin else "deleted",
          "H odd proportions by order:", {k:str(F(n,H)) for k,n in sorted(odd.items())})
    print("without any Frobenius filters: min odd G",min(map(odd_G,candidates)),
          "odd fixed upper bound",fix_upper,"delta lower bound",blind,"margin",blind-cut)
    ds = [d for i in range(16) for d in (2**i,(G>>15)*2**i)]
    survivors = [c for c in candidates if all(frobenius_ok(c,d) for d in ds)]
    print("surviving sign choices:",len(survivors),"odd G:",set(map(odd_G,survivors)))
    if survivors:
        for og in sorted(set(map(odd_G,survivors))):
            oh = F(sum(odd.values()),H); o9 = F(odd[9],H)
            lb = og-oh+F(2,3)*o9
            print("Th order-9 certificate: odd G, odd H, order-9 H, lower bound, margin:",
                  og,oh,o9,lb,lb-cut)
```
