```python
from collections import defaultdict
from functools import cache
from itertools import permutations

H = {(0, 0, 0, 0): 1}
for i, l in permutations(range(3), 2):
    for e in (0, 1):
        D = defaultdict(int, H)
        for key, c in H.items():
            w = list(key)
            w[i] += 1
            w[l] -= 1
            w[3] += e
            D[tuple(w)] -= c
        H = {key: c for key, c in D.items() if c}
orb = defaultdict(lambda: [0]*7)
for (u,v,w,e), c in H.items():
    orb[tuple(sorted((u,v,w)))][e] += c
assert orb[(0,0,0)] == [6,12,18,18,18,12,6]

def times_qint(f, n, cap):
    out = []
    a = 0
    for j in range(min(len(f)+n-1, cap+1)):
        if j < len(f):
            a += f[j]
        if j >= n:
            a -= f[j-n]
        out.append(a)
    return out

def run(s):
    # The total absolute mass before G is <= 2^12 (s+1) 2^(4s).
    width = (4*s + (s+1).bit_length() + 13 + 7)//8
    bits = 8*width

    def gb(n,r):
        return g(n,min(r,n-r)) if 0 <= r <= n else 0

    @cache
    def g(n,r):
        return 1 if r == 0 else gb(n-1,r-1) + (gb(n-1,r) << (bits*r))

    P = N = 0
    for delta, h in orb.items():
        x,y,z = (s+d for d in delta)
        if x < 0 or z > 2*s:
            continue
        T = 0
        for p in range(z-s,s+1):
            v = p-(z-s)
            T += (gb(s,p)*gb(s,v)*gb(2*s-p-v,x-v)) << (bits*p*v)
        L = sum(d*d for d in delta)//2
        for i,c in enumerate(h):
            if c > 0:
                P += (c*T) << (bits*(L+i))
            elif c < 0:
                N += (-c*T) << (bits*(L+i))
    g.cache_clear()
    size = (max(P.bit_length(),N.bit_length())+bits-1)//bits
    def digits(a):
        b = a.to_bytes(size*width,"little")
        return [int.from_bytes(b[i:i+width],"little") for i in range(0,len(b),width)]
    raw = [x-y for x,y in zip(digits(P),digits(N))]
    assert all(c%6 == 0 for c in raw)
    while raw and raw[-1] == 0:
        raw.pop()
    A = [c//6 for c in raw]
    E = (5*s*s+9*s)//2
    for i in range(2,s+1):
        for n in (i,i+2,i+4):
            A = times_qint(A,n,10**6)
    assert len(A) <= E+1 and A[0] == 1
    F = [1]
    for i in range(1,3*s+1):
        F = times_qint(F,i,s+5)
    def at(f,j):
        return f[j] if j < len(f) else 0
    assert all(at(F,j) == at(A,j) for j in range(s+1))
    gaps = [at(F,j)-at(A,j) for j in range(s+1,s+6)]
    bad = [(E-j,c) for j,c in enumerate(A) if c < 0]
    return (E+1-len(A), E, A[-1], A[0], sum(c==0 for c in A),
            bad[:1], at(A,s+1), gaps, sum(c<0 for c in raw))

print("s lo E lowcoef highcoef holes first_negative A[E-s-1] factorial_minus_A inner_negatives",flush=True)
for s in range(1,17):
    print(s,*run(s),flush=True)
```
