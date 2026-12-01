```python
from math import comb
from itertools import permutations, product
from collections import Counter
from time import monotonic

N = 192
start = monotonic()
core = [(a,b) for a in range(3) for b in range(3,6) if (a,b) != (0,3)]
def nullity(k):
    p = list(range(6))
    def root(a):
        while p[a] != a:
            a = p[a]
        return a
    z = 0
    for e,(a,b) in enumerate(core + [(0,3)]):
        if k >> e & 1:
            a,b = root(a),root(b)
            if a == b:
                z += 1
            else:
                p[a] = b
    return z
nu = list(map(nullity,range(512)))
def cyclic(k):
    return all(nu[k ^ (1<<e)] < nu[k] for e in range(9) if k >> e & 1)
def joined(k):
    return nu[k|256] > nu[k]
perms = []
for p,q,f in product(permutations((1,2)),permutations((4,5)),range(2)):
    v = [0,*p,3,*q]
    if f:
        v = [(u+3)%6 for u in v]
    perms.append([core.index(tuple(sorted((v[a],v[b])))) for a,b in core])
canon = [min(sum(1<<p[e] for e in range(8) if k>>e&1) for p in perms)
         for k in range(256)]

valid = {'B':[k for k in range(256) if cyclic(k)],
         'X':[k for k in range(256) if cyclic(k|256)]}
valid['Z'] = valid['X']
reps = {t:sorted({canon[k] for k in ks},key=int.bit_count) for t,ks in valid.items()}
base = {(t,k):nu[k|(256 if t!='B' else 0)] for t in reps for k in reps[t]}
lower, same = {},{}
for t in reps:
    for k in reps[t]:
        a,b = Counter(),Counter()
        for u in (('B',) if t=='B' else ('B','X')):
            for h in valid[u]:
                if h&k == h:
                    a[u,canon[h]] += 1
        for h in valid[t]:
            if h!=k and h&k==h:
                b[t,canon[h]] += 1
        if t!='B':
            for h in valid['B']:
                if h&k==h and (t!='Z' or not joined(h)):
                    b['B',canon[h]] += 1
        lower[t,k],same[t,k] = a,b

# H(1) <= 2^(r-1) times the number of maximal chains (Theorem 4.9).
# Every chain is determined by an ordered sequence of at most r edge labels.
# X_i can be represented with just one additional singleton link.
width = ((N+4)*(1+(2*N+9).bit_length())+9)//8
bits = 8*width
B = 1<<bits
H = {}

def coeffs(value,R):
    raw = value.to_bytes(width*R,'little')
    return [int.from_bytes(raw[j:j+width],'little') for j in range(0,len(raw),width)]

def dyadic_sign(h,a,s):
    # Sign at -a/2^s, using only integers.
    v = h[-1]
    shift = 0
    for c in reversed(h[:-1]):
        shift += s
        v = (c<<shift) - a*v
    return (v>0)-(v<0)

def normalize(a,s):
    if not a:
        return (0,0)
    while s and not (a&1):
        a >>= 1
        s -= 1
    return a,s

def negative_certificate(h,n,refine):
    d = len(h)-1
    if d%2:
        q = [h[0]]
        for c in h[1:-1]:
            q.append(c-q[-1])
        assert q[-1]==h[-1]
    else:
        q = h
    assert q==q[::-1] and q[0]>0
    want = len(q)//2
    prev = dyadic_sign(q,1,0)
    if not prev:
        return None
    crossings = 0
    pt = (1,0)
    for t in range(n+20):
        target = max(1,(n+4)//(3+t*t//4))
        logpieces = (target-1).bit_length()+refine
        pieces = 1<<logpieces
        for b in range(1,pieces+1):
            a,s = normalize(2*pieces-b,t+1+logpieces)
            v = dyadic_sign(q,a,s)
            if not v:
                continue
            if prev!=v:
                crossings += 1
                if crossings==want:
                    assert v==1
                    return crossings,pt,(a,s)
            prev,pt = v,(a,s)
    if prev<0 and crossings+1==want:
        return want,pt,(0,0)
    return None

for i in range(N+1):
    # Binomial moments shared by every parent core. The two moments
    # implement multiplication by (1-x)Q_d = 1-x^(d+1).
    moments = {}
    weights = [comb(i,j)*(-1 if (i-j)%2 else 1) for j in range(i)]
    for u in ('B','X'):
        for h in reps[u]:
            v0 = v1 = 0
            for j in range(i):
                if not (j+base[u,h]):
                    continue
                l = i-j
                v = weights[j]*H[u,h,j]
                if u=='X':
                    v <<= l
                v0 += v
                v1 += v << (bits*l)
            moments[u,h] = v0,v1

    for t in ('B','X','Z'):
        if t=='Z' and i==0:
            continue
        for k in reps[t]:
            b0 = base[t,k]
            R = i+b0
            if R==0:
                H[t,k,i] = 1
                continue
            y = (1-(1<<(bits*R))) * (-1 if R%2==0 else 1)
            for (u,h),c in lower[t,k].items():
                e = b0-base[u,h]
                v0,v1 = moments[u,h]
                y += (-c if e%2==0 else c)*(v0-(v1 << (bits*(e+1))))
            for (u,h),c in same[t,k].items():
                if i+base[u,h]==0:
                    continue
                e = b0-base[u,h]
                assert e>0
                v = H[u,h,i]
                y += (-c if e%2==0 else c)*(v-(v << (bits*(e+1))))
            value,rem = divmod(y,1-B)
            assert rem==0 and value>0
            H[t,k,i] = value
        if t=='Z' and i>1:
            for k in reps[t]:
                del H[t,k,i-1]

    if i<4:
        continue
    h = coeffs(H['Z',255,i],i+4)
    assert h==h[::-1] and h[0]==20*2**i-6 and min(h)>0
    if i==4:
        assert h[:4]==[314,36809,467680,1491885]
    cert = next((c for ref in range(4) if (c:=negative_certificate(h,i,ref)) is not None),None)
    if cert is None:
        print("Unresolved n:",i,"full H, ascending:",h,flush=True)
        break
    if i in (4,36,64,96,128,160,192):
        print("n",i,"degree",len(h)-1,"roots in (-1,0)",cert[0],
              "nearest-zero bracket (-a/2^s endpoints)",cert[1:],
              "elapsed",round(monotonic()-start,1),flush=True)
else:
    print("All 189 parameters n=4..192 have n+3 distinct strictly negative H roots.",flush=True)
```
