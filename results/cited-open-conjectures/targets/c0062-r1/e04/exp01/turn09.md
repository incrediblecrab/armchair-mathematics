```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations

H = {(0,0,0,0): 1}
for i,j in permutations(range(3),2):
    for k in (0,1):
        nxt = defaultdict(int,H)
        for key,c in H.items():
            w = list(key)
            w[i] += 1
            w[j] -= 1
            w[3] += k
            nxt[tuple(w)] -= c
        H = {key:c for key,c in nxt.items() if c}
orb = defaultdict(Counter)
for (e,f,d,k),c in H.items():
    orb[tuple(sorted((e,f,d)))][k] += c

# Certify where the symbolic layers from turn 5 give the ACTUAL
# coefficient. For each tail record (u-order per selection, z-exponent
# per selection before u=z^s, is numerator). Repeated selections from
# a numerator cost an additional binom(n,2), by Euler's identity.
def tails(e,f,d,v):
    return ([(1,1+a-v,True) for a in (-d,0,e,f)]
            + [(2,1-d-2*v,False),(3,1,True)]
            + [(1,a,False) for a in (1,1,1,3,5)])

def minima(delta,v,M):
    e,f,d = delta
    Q = [(0,1)]+[(10**6,0)]*M
    for step,offset,num in tails(e,f,d,v):
        new = []
        for m in range(M+1):
            pairs = []
            for n in range(m//step+1):
                val,sgn = Q[m-step*n]
                pairs.append((val+n*offset+(n*(n-1)//2 if num else 0),
                              sgn*(-1 if num and n%2 else 1)))
            lo = min(a for a,b in pairs)
            new.append((lo,sum(b for a,b in pairs if a==lo)))
        Q = new
    return Q

M = 7
best = [10**6]*(M+1)
signed = [0]*(M+1)
invalid = [10**6]*5
for delta,h in orb.items():
    e,f,d = delta
    L = sum(i*i for i in delta)//2
    i0 = min(i for i,c in h.items() if c)
    # The v-dependent exponent has form v(v+d-l), l<=m.
    for v in range(M+1):
        for m,(cost,sgn) in enumerate(minima(delta,v,M)):
            j = L+i0+v*(v+d)+cost
            if j < best[m]:
                best[m],signed[m] = j,0
            if j == best[m]:
                signed[m] += h[i0]*sgn
    # In the unrestricted moment sum, the first invalid v is
    # s-max(d,-e)+1. For s>=8 this is >=5, beyond every vertex
    # for m<=4. Increasing s by one raises the minimum exponent
    # by at least 2v+1+d, hence by more than four.
    s = 8
    v = s-max(d,-e)+1
    assert v >= 5
    for m,(cost,sgn) in enumerate(minima(delta,v,4)):
        invalid[m] = min(invalid[m], m*s+L+i0+v*(v+d)+cost)

print("order, lower offset relative to m*s, signed mass at minimum / 6:",
      [(m,best[m],(signed[m],6)) for m in range(M+1)],flush=True)
print("lowest possible artificial exponents at s=8, orders 0..4:",invalid,flush=True)
assert min(invalid) > 4*8-2
assert best[4] == -2 and signed[4] == 6
# In an actual valid pattern all tail factors start at positive
# z-degree after u=z^s. Every term of order >=5 thus contains a
# subterm of order 5,6,or 7 (the largest step is 3). The following
# inequalities at s=8 only improve as s grows.
assert min(8*m+best[m] for m in (5,6,7)) > 4*8-2
print("For all s>=8, orders 0..3 are exact through j=4s-3;",
      "at j=4s-2 the omitted coefficient of the factorial ratio is +1.",flush=True)

# Compare these sharp boundaries independently with finite Gaussians.
def fac(f,i,inv):
    if inv:
        for j in range(i,len(f)):
            f[j] += f[j-i]
    else:
        for j in range(len(f)-1,i-1,-1):
            f[j] -= f[j-i]

nums = [
    {0:1},
    {1:-1,3:-1,5:-1},
    {0:1,1:3,2:-1,3:1,4:1,5:1,6:1,7:-1,8:1,9:1,11:1},
    {0:-4,1:-4,2:-2,3:-3,4:-3,5:-5,6:-3,7:1,8:-2,9:1,10:-2,
     11:1,13:1,15:-1,16:-1,18:-1}
]

def check(s):
    J = 4*s-2
    width = (4*s+(s+1).bit_length()+21)//8
    bits = 8*width
    mask = (1 << (bits*(J+1)))-1
    @cache
    def gb(n,r):
        if not 0<=r<=n:
            return 0
        r = min(r,n-r)
        f = [1]+[0]*J
        for i in range(1,r+1):
            fac(f,n-r+i,False)
            fac(f,i,True)
        return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in f),'little')
    pos = neg = 0
    for (e,f,d),h in orb.items():
        L = (e*e+f*f+d*d)//2
        T = 0
        for v in range(min(s-d,s+e,s+f)+1):
            p = v+d
            if L+p*v>J:
                break
            term = gb(s,p)*gb(s,v)*gb(2*s-p-v,s+e-v)
            T = (T+(term << (bits*p*v))) & mask
        for i,c in h.items():
            if c>0: pos = (pos+((c*T) << (bits*(L+i)))) & mask
            if c<0: neg = (neg+((-c*T) << (bits*(L+i)))) & mask
    gb.cache_clear()
    def digits(a):
        b = a.to_bytes((J+1)*width,"little")
        return [int.from_bytes(b[i:i+width],"little") for i in range(0,len(b),width)]
    R = [a-b for a,b in zip(digits(pos),digits(neg))]
    assert all(c%6==0 for c in R)
    R = [c//6 for c in R]
    ex = Counter({1:3})
    for i in range(2,s+1): ex.update((i,i+2,i+4))
    ex.subtract(range(1,3*s+1))
    for n,h in ex.items():
        for _ in range(abs(h)): fac(R,n,h<0)
    pred = [0]*(J+1)
    for m,N in enumerate(nums):
        f = [N.get(i,0) for i in range(J+1)]
        for n in range(1,m+1): fac(f,n,True)
        for i in range(J+1-m*s):
            pred[m*s+i] += f[i]
    diff = [(j,R[j]-pred[j]) for j in range(J+1) if R[j]!=pred[j]]
    print("s",s,"actual minus orders 0..3: first mismatch",diff[:1],
          "last offset checked",J,flush=True)
    if s>=8: assert diff == [(J,1)]

for s in (2,3,4,5,6,7,8,12,16,24,32,48,64):
    check(s)
```
