```python
from itertools import combinations
from math import gcd, isqrt
from collections import Counter
from hashlib import sha256
import numpy as np

S = (0,1,3,8,46,51,53,54)
def mask(I):
    return sum(1 << i for i in I)
def indices(h):
    return tuple(i for i in range(h.bit_length()) if h >> i & 1)
def reflect(I):
    return tuple(I[-1]-i for i in reversed(I))
def normalize(I):
    d = gcd(*(i-I[0] for i in I[1:]))
    v = tuple((i-I[0])//d for i in I)
    return min(v,reflect(v))
def placements(I):
    for d in range(1,56//I[-1]+1):
        m = mask(i*d for i in I)
        for t in range(57-d*I[-1]):
            yield m << t

# Require positive square witnesses, independently of whether historical
# short-pattern exclusions allowed zero. Keep a primitive integer witness.
W = {}
def witness(I,a,q):
    d = gcd(*(i-I[0] for i in I[1:]))
    v = tuple((i-I[0])//d for i in I)
    a,q = a+I[0]*q,d*q
    if reflect(v) < v:
        a,q,v = a+v[-1]*q,-q,reflect(v)
    g = gcd(a,q)
    s = isqrt(g)
    assert s*s == g
    a,q = a//g,q//g
    if min(a,a+q*v[-1]) <= 0:
        return
    if v not in W or max(a,a+q*v[-1]) < max(W[v][0],W[v][0]+v[-1]*W[v][1]):
        assert all(isqrt(a+i*q)**2 == a+i*q for i in v)
        W[v] = a,q

for q in range(1,1025):
    rows = {}
    for x in range(1,9*q//4+6):
        rows.setdefault(x*x%q,[]).append(x*x)
    for row in rows.values():
        lo = 0
        for hi,y in enumerate(row):
            while y-row[lo] > 18*q:
                lo += 1
            if hi-lo >= 4:
                for v in combinations(row[lo:hi],4):
                    witness(v+(y,),0,1)

M = 64*63*5*11
qr = np.zeros(M,dtype=bool)
s = np.arange(M,dtype=np.int64)
qr[s*s%M] = True
for L in range(4,19):
    j = np.arange(1,L,dtype=np.int64)[:,None]
    for a in range(2,1025):
        b = np.arange(1,a,dtype=np.int64)
        b = b[np.gcd(a,b)==1]
        z = L*(L*b*b+(a*a-b*b)*j)
        pot = qr[z%M]
        for c in np.flatnonzero(pot.sum(axis=0)>=3):
            mids = [int(i)+1 for i in np.flatnonzero(pot[:,c])
                    if isqrt(int(z[i,c]))**2 == int(z[i,c])]
            for v in combinations(mids,3):
                bb = int(b[c])
                witness((0,)+v+(L,),L*L*bb*bb,L*(a*a-bb*bb))
print("positively witnessed short classes:",len(W),flush=True)

old = [
(1,2,31,53,55),(1,11,12,23,24),(2,24,26,53,55),(3,22,25,51,54),
(1,3,13,53,54),(1,23,41,52,54),(1,2,12,53,55),(1,11,30,41,52),
(2,13,18,31,53),(2,13,18,41,53),(2,13,27,41,53),(2,13,31,41,53),
(2,13,18,48,53),(1,12,22,51,53),(1,22,35,40,53),(2,13,18,31,52),
(2,13,31,46,53),(2,27,38,41,53),(1,12,15,51,53),(1,12,17,30,51),
(2,18,27,31,51),(5,22,35,40,53),(2,27,31,48,53),(1,12,37,40,52),
(3,4,10,13),(2,52,54)]
avoid = set(placements((0,1,2,3)))
for tail in old:
    v = (0,)+tail
    avoid.update(placements(v))
    avoid.update(placements(reflect(v)))
for tail in combinations(range(1,19),4):
    v = (0,)+tail
    if gcd(*tail)==1 and normalize(v) not in W:
        avoid.update(placements(v))

windows = set()
for k,L in [(k,((3*k-(2 if k%2 else 1))**2-1)//24) for k in range(5,13)]+[(13,54)]:
    for d in range(1,56//(k-1)+1):
        for t in range(57-(k-1)*d):
            windows.add((mask(range(t,min(57,t+L*d),d)),k))
B = mask(i for i in range(57) if isqrt(1+24*i)**2==1+24*i)
B52 = B & ((1<<52)-1)
ties = {B52,mask(reflect(indices(B52)))}
def passes_lengths(h):
    if any((h&w).bit_count() >= k for w,k in windows):
        return False
    for t in range(6):
        z = (h>>t)&((1<<52)-1)
        if z.bit_count()==12 and z not in ties:
            return False
    return True

out = set()
for offset in range(3):
    A = mask(i+offset for i in S)
    ban = {}
    for w in avoid:
        z = w&~A
        assert z, ("anchor set already excluded",indices(w))
        if z.bit_count() <= 5:
            b = 1 << (z.bit_length()-1)
            ban[z^b] = ban.get(z^b,0)|b
    def visit(h,left,choices,subs):
        while choices.bit_count() >= left:
            b = choices & -choices
            choices ^= b
            if left==1:
                H = A|h|b
                if passes_lengths(H):
                    assert H not in out
                    out.add(H)
                continue
            new = tuple(z|b for z in subs)
            nex = choices
            for z in new:
                nex &= ~ban.get(z,0)
            visit(h|b,left-1,nex,subs+new)
    visit(0,5,((1<<57)-1)&~A&~ban.get(0,0),(0,))
print("distinct excluded masks surviving enumerated prior filters:",len(out))
print("SHA256 sorted little-endian uint64:",sha256(b''.join(
    h.to_bytes(8,'little') for h in sorted(out))).hexdigest())
print("benchmark overlap:",sorted(Counter((h&B).bit_count() for h in out).items()))
reps = {}
bylen = Counter()
for h in sorted(out):
    I = indices(h)
    assert len(I)==13 and all(w&h!=w for w in avoid)
    F = tuple(i-I[0] for i in I)
    K = min(F,reflect(F))
    bylen[F[-1]+1] += 1
    reps[K] = reps.get(K,0)+1
print("placed counts by minimal length:",sorted(bylen.items()))
print("translation/reflection classes, with their counts:")
for I,c in sorted(reps.items()):
    print(I,c)
if out:
    I = min(reps)
    short = sorted({normalize(v) for v in combinations(I,5) if normalize(v)[-1]<=18})
    print("sample short-class certificates: normalized indices, (a,q), roots")
    for v in short:
        a,q = W[v]
        print(v,(a,q),tuple(isqrt(a+i*q) for i in v))
```
