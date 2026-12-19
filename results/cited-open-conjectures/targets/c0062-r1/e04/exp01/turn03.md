```python
from collections import Counter, defaultdict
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
orb = defaultdict(Counter)
for (u,v,w,e), c in H.items():
    orb[tuple(sorted((u,v,w)))][e] += c
assert [orb[(0,0,0)][i] for i in range(7)] == [6,12,18,18,18,12,6]

def factor(f,n,inverse=False):
    if inverse:
        for i in range(n,len(f)):
            f[i] += f[i-n]
    else:
        for i in range(len(f)-1,n-1,-1):
            f[i] -= f[i-n]

def probe(s):
    J = 3*s+18
    width = (4*s + (s+1).bit_length() + 21)//8
    bits = 8*width
    mask = (1 << (bits*(J+1)))-1
    inv = [[1]+[0]*J]
    for r in range(1,s+1):
        f = inv[-1].copy()
        factor(f,r,True)
        inv.append(f)
    @cache
    def gauss(n,r):
        f = inv[r].copy()
        for i in range(n-r+1,min(n,J)+1):
            factor(f,i)
        assert min(f) >= 0
        return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in f),'little')
    def gb(n,r):
        return gauss(n,min(r,n-r)) if 0 <= r <= n else 0
    P = N = 0
    for d,h in orb.items():
        x,y,z = [s+i for i in d]
        L = sum(i*i for i in d)//2
        if x < 0 or z > 2*s:
            continue
        T = 0
        for p in range(z-s,s+1):
            v = p-(z-s)
            if L+p*v > J:
                break
            term = ((gb(s,p)*gb(s,v)) & mask)*gb(2*s-p-v,x-v)
            T = (T + (term << (bits*p*v))) & mask
        for e,c in h.items():
            if c > 0:
                P = (P + ((c*T) << (bits*(L+e)))) & mask
            elif c < 0:
                N = (N + ((-c*T) << (bits*(L+e)))) & mask
    gauss.cache_clear()
    def digits(i):
        b = i.to_bytes((J+1)*width,'little')
        return [int.from_bytes(b[k:k+width],'little') for k in range(0,len(b),width)]
    raw = [a-b for a,b in zip(digits(P),digits(N))]
    assert all(c%6 == 0 for c in raw)
    inner = [c//6 for c in raw]

    # Divide the reversed requested coefficient by the unit series [3s]_z!.
    ratio = inner.copy()
    ex = Counter({1:3})
    for i in range(2,s+1):
        ex.update((i,i+2,i+4))
    ex.subtract(range(1,3*s+1))
    for n,h in ex.items():
        for _ in range(abs(h)):
            factor(ratio,n,h<0)
    assert ratio[:s+1] == [1]+[0]*s and ratio[s+1] == -1

    # Probe the entire first correction, not just its leading coefficient.
    corr = [-c for c in ratio[s+1:]]
    scaled = corr.copy()
    for n in (1,2):
        factor(scaled,n)
    dev = [(r,c) for r,c in enumerate(scaled) if c != (r==0)]
    A = inner.copy()
    for i in range(2,s+1):
        for n in (i,i+2,i+4):
            factor(A,n)
            factor(A,1,True)
    lo = 2*s
    E = (5*s*s+9*s)//2
    upto = min(E-lo,J)
    print("s",s,"tested unprotected offsets",(s+1,upto),
          "min",min(A[s+1:upto+1]),"at first",A[s+1],
          "first departures in (1-z)(1-z^2)*correction from 1:",dev[:7],
          flush=True)
    if s in (16,32,64):
        print("correction coefficients 0..15:",corr[:16],flush=True)

for s in (4,5,6,8,10,12,16,20,24,32,40,48,64):
    probe(s)
```
