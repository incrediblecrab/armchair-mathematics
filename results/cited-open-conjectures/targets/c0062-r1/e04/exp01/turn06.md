```python
from collections import Counter, defaultdict
from functools import cache
from itertools import permutations
from math import gcd

H = {(0,0,0,0): 1}
for i,j in permutations(range(3),2):
    for k in (0,1):
        hh = defaultdict(int,H)
        for key,c in H.items():
            w = list(key)
            w[i] += 1
            w[j] -= 1
            w[3] += k
            hh[tuple(w)] -= c
        H = {key:c for key,c in hh.items() if c}
orb = defaultdict(Counter)
for (e,f,d,k),c in H.items():
    orb[tuple(sorted((e,f,d)))][k] += c

# Bound the loss from the unrestricted Durfee sum coefficientwise.
# A rectangle overflow is charged by removing its largest part (or
# conjugating first for a length overflow). The four thresholds are
# s+1-v+a, a=-d,0,e,f. The extra moment z^(-v) evaluates to 1+z^d
# times the unweighted Durfee sum: split 1=z^v+(1-z^v).
D, N = Counter(), Counter()
for (e,f,d),h in orb.items():
    L = (e*e+f*f+d*d)//2
    for i,c in h.items():
        D[L+i] += c
        for a in (-d,0,e,f):
            for b in (0,d):
                N[L+i+a+b] += abs(c)
assert min(j for j,c in N.items() if c) >= 0
assert all(c%6==0 for c in N.values())
P = {j:c//6 for j,c in N.items() if c}
den_factors = (2,2,3,3,4,5)
D0 = Counter({0:1})
for n in den_factors:
    prev = D0.copy()
    for i,c in prev.items():
        D0[i+n] -= c
assert all(D[i]==6*D0[i] for i in D.keys()|D0.keys())
print("V numerator in increasing degree:",[P.get(i,0) for i in range(max(P)+1)])
print("V denominator factors (1-z^n):",(1,)+den_factors,"numerator at 1:",sum(P.values()))

# Independent finite check of the coefficientwise majorant on individual
# shifts, including the patterns absent from the finite branching sum.
def fac(f,i,inv):
    if inv:
        for j in range(i,len(f)):
            f[j] += f[j-i]
    else:
        for j in range(len(f)-1,i-1,-1):
            f[j] -= f[j-i]

def check(s):
    J = s*s+10
    width = (4*s+(s+1).bit_length()+40+7)//8
    bits = 8*width
    @cache
    def gb(n,r):
        if not 0<=r<=n: return 0
        r = min(r,n-r)
        f = [1]+[0]*(r*(n-r))
        for i in range(1,r+1):
            fac(f,n-r+i,False)
            fac(f,i,True)
        return int.from_bytes(b''.join(c.to_bytes(width,'little') for c in f),'little')
    L = [1]+[0]*J
    for i in range(1,J+1):
        fac(L,i,True)
        fac(L,i,True)
    boundbase = L.copy()
    fac(boundbase,1,True)
    count = 0
    for e,f,d in orb:
        T = 0
        for v in range(max(0,min(s-d,s+e,s+f)+1)):
            p = v+d
            T += (gb(s,p)*gb(s,v)*gb(2*s-p-v,s+e-v)) << (bits*p*v)
        b = T.to_bytes(width*(J+1),'little')
        offsets = [s+1+a+k for a in (-d,0,e,f) for k in (0,d)]
        for j in range(J+1):
            loss = L[j]-int.from_bytes(b[j*width:(j+1)*width],'little')
            upper = sum(boundbase[j-i] for i in offsets if i<=j)
            assert 0<=loss<=upper,(s,(e,f,d),j,loss,upper)
            count += 1
    return count
print("individual loss inequalities checked:",sum(check(s) for s in range(4,17)),flush=True)

# For b=floor(s/3), use the block of m=3(s-b) factors of G_s with
# indices i>b. Compare it with U=(1-z)^(-m). At j<=J, U[j-h]/U[j]
# <=r^h for r=J/(J+m-1). The block misses at most m*r^(b+1)*U[j].
# The normalized error costs at most r^(s+1)*V(r)*U[j].
def certified(s,J):
    if not J: return True
    b = s//3
    m = 3*(s-b)
    a,h = J,J+m-1
    g = gcd(a,h)
    a,h = a//g,h//g
    den = (1,)+den_factors
    deg = max(max(P),sum(den))
    Q = h**(deg-sum(den))
    for k in den:
        Q *= h**k-a**k
    M = sum(c*a**i*h**(deg-i) for i,c in P.items())
    return m*a**(b+1)*h**(s-b)*Q + a**(s+1)*M < h**(s+1)*Q

for s in (16,32,64,80,128,256,512,1024,2048,4096,8192):
    low,high = 0,1
    while certified(s,high):
        low,high = high,2*high
    while high-low>1:
        mid = (low+high)//2
        if certified(s,mid): low = mid
        else: high = mid
    print("s",s,"all upper coefficients certified positive for 0 <= j <=",low,
          "first offset not certified by bound",high,flush=True)
```
