```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product, combinations
from math import gcd, prod
from time import monotonic
import numpy as np

start = monotonic()
q, K = 3, 12
P = np.array(list(product(range(q), repeat=3)), dtype=np.int16)
place = np.array([9, 3, 1], dtype=np.int16)
ALL = (1 << 27)-1

def mask(it):
    return sum(1 << int(i) for i in it)

lines = {mask((i,j,int(((-P[i]-P[j]) % 3) @ place))) for i,j in combinations(range(27),2)}
planes = {mask(np.flatnonzero(P @ v % 3 == a)) for v in P[1:] for a in range(3)}
flats = [[1 << i for i in range(27)], sorted(lines), sorted(planes), [ALL]]
assert list(map(len,flats)) == [27,117,39,1]
small = {0}
for y in planes:
    s = y
    while s:
        small.add(s)
        s = (s-1) & y

def affine_orbits():
    mats = np.array(list(product(range(3),repeat=9)),dtype=np.int16).reshape(-1,3,3)
    mats = mats[(np.cross(mats[:,0],mats[:,1])*mats[:,2]).sum(axis=1)%3 != 0]
    linear = ((P @ mats) % 3) @ place
    trans = ((P[:,None,:]+P[None,:,:]) % 3) @ place
    assert len(linear)==11232
    def tables(perms):
        out = []
        for lo in range(0,27,7):
            a = np.zeros((1 << min(7,27-lo),len(perms)),dtype=np.int32)
            for i in range(1,len(a)):
                b = i & -i
                a[i] = a[i-b] | (np.int32(1) << perms[:,lo+b.bit_length()-1].astype(np.int32))
            out.append(a)
        return out
    gl,tr = tables(linear),tables(trans)
    storage = bytearray(1<<27)
    used = np.frombuffer(storage,dtype=np.uint8)
    reps,aliases = {},{}
    t = 0
    while t>=0:
        shifts = np.zeros(27,dtype=np.int32)
        for i,a in enumerate(tr):
            shifts |= a[(t>>(7*i)) & 127]
        orbit = np.zeros((27,len(linear)),dtype=np.int32)
        for i,a in enumerate(gl):
            orbit |= a[(shifts>>(7*i)) & 127]
        size,rem = divmod(27*11232,int(np.count_nonzero(orbit==t)))
        assert rem==0
        reps[t] = size
        if t in small:
            aliases.update(dict.fromkeys(np.unique(orbit).tolist(),t))
        used[orbit] = 1
        t = storage.find(b"\0",t+1)
    assert sum(reps.values())==1<<27 and aliases.keys()==small
    return reps,aliases

reps,aliases = affine_orbits()
print("full plane at infinity over F3, nonempty affine thin-set orbits:",len(reps)-1,
      "labelled:",sum(s for t,s in reps.items() if t),
      "elapsed",round(monotonic()-start,1),flush=True)

@cache
def gauss(n,j):
    if not 0<=j<=n: return 0
    if not j: return 1
    return gauss(n-1,j-1)+q**j*gauss(n-1,j)

# t=-1 means all quotient points full. Otherwise all points at infinity
# are full and the nonempty thin set t is embedded in the affine chart.
@cache
def links(d,t):
    out = Counter()
    n = d if t==-1 else d-1
    for e in range(n+1):
        for h in range(e+1):
            out[e,-1,h] += gauss(n,e)*gauss(e,h)
    if t==-1: return tuple(out.items())
    s,S = next((s,y) for s,row in enumerate(flats) for y in row if t & ~y == 0)
    assert s<=n
    for c in range(s+1):
        for C in flats[c]:
            if C & ~S or not t&C: continue
            u = aliases.get(t&C,t&C)
            for b in range(c,n+1):
                # Affine b-flats B meeting the thin affine hull S exactly in C.
                m = gauss(n-s,b-c)*q**((s-c)*(b-c))
                if not m: continue
                for e in range(b+1,d+1):
                    # The child's projection is the closure of an affine
                    # (e-1)-flat containing B; its kernel is the closure of B.
                    out[e,u,e-1-b] += m*gauss(n-b,e-1-b)
    return tuple(out.items())

bound = prod((q**i-1)//(q-1) for i in range(1,K+5))
bits = bound.bit_length()+1
B = 1<<bits
D = [1,1]
for c in range(2,K+5):
    D.append(D[-1]-B*D[-2])

@cache
def weights(k,d,e,h):
    row = []
    for j in range(k-h+1):
        c = d+k-e-j
        if c<=0: continue
        m = (-1 if c%2==0 else 1)*gauss(k,j)*prod(q**(k-j)-q**a for a in range(h))
        row.append((j,m*D[c],m*D[c-1]))
    return tuple(row)

@cache
def partial(k,d,e,t,h):
    a = v = 0
    for j,wa,wv in weights(k,d,e,h):
        x = pair(j,e,t)[0]
        a += x*wa
        v += x*wv
    return a,v

@cache
def pair(k,d,t):
    if d==0: return (1,1) if k==0 else (0,0)
    if k and t!=-1 and d==1: return (0,0)
    a = v = 0
    for (e,u,h),m in links(d,t):
        aa,vv = partial(k,d,e,u,h)
        a += m*aa
        v += m*vv
    return a,v

def gamma(k,t):
    v = pair(k,4,t)[1]
    p = tuple((v>>(bits*i)) & (B-1) for i in range((k+3)//2+1))
    assert all(0<a<=bound for a in p) and v==sum(a<<(bits*i) for i,a in enumerate(p))
    return p

def prim(a):
    while a and not a[-1]: a.pop()
    if not a: return []
    g = gcd(*a)
    return [x//g for x in a]

@cache
def roots(p):
    seq = [prim(list(p))]
    b = prim([i*p[i] for i in range(1,len(p))])
    while b:
        a = seq[-1][:]
        seq.append(b)
        while len(a)>=len(b):
            h = len(a)-len(b)
            c = a[-1]*(1 if b[-1]>0 else -1)
            a = prim([abs(b[-1])*x-(c*b[i-h] if i>=h else 0) for i,x in enumerate(a)])
        b = [-x for x in a]
    if len(seq[-1])>1:
        from sympy import Poly, symbols
        sf = Poly.from_list(list(reversed(p)),gens=symbols('z')).sqf_part()
        return roots(tuple(map(int,reversed(sf.all_coeffs()))))
    def var(s):
        s = [x>0 for x in s if x]
        return sum(a!=b for a,b in zip(s,s[1:]))
    return len(p)-1,var([b[-1]*(-1)**(len(b)-1) for b in seq])-var([b[0] for b in seq])

assert roots((4,12,13,6,1))==(2,2)
assert roots((1,0,1))==(2,0)
seen = [set() for _ in range(K-1)]
by_size = {}
for t,size in reps.items():
    if not t: continue
    for k in range(2,K+1):
        p = gamma(k,t)
        if p not in seen[k-2]:
            d,z = roots(p)
            if d!=z:
                print("CANDIDATE: F3, full plane x0=0, affine thin mask (1,a,b,c) at bit 9a+3b+c:",
                      t,"rank",k+4,"gamma",p,"square-free degree, negative roots",d,z,flush=True)
                raise SystemExit
            seen[k-2].add(p)
        if k==2:
            a,b,c = p
            row = (Fraction(4*a*c,b*b),t,size,p)
            by_size[t.bit_count()] = max(row,by_size.get(t.bit_count(),row))
print("rank 6..16: (degree, square-free degree, negative roots) -> distinct gamma:",
      [dict(Counter((len(p)-1,*roots(p)) for p in row)) for row in seen])
print("rank-6 maximum (ratio, affine thin mask, multiplicity, gamma):",max(by_size.values()))
print("maximum by selected affine sizes:",
      [(w,by_size[w][0]) for w in (1,3,6,9,12,15,18,21,24,27)],
      "elapsed",round(monotonic()-start,1),flush=True)
```
