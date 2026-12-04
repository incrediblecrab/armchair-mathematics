```python
from math import isqrt
from fractions import Fraction
import numpy as np
from sympy import symbols, cancel, integer_nthroot

# Check necessity as well as sufficiency directly on the six-weight profile.
# Divide one reflected pair's signed centered moments by (-1)^(h+r) D_r.
h, r = symbols("h r")
u = r*(r+1)
pair = [cancel(((h+r+1)*r**j - (h-r)*(-1-r)**j)/(2*r+1))
        for j in range(5)]
assert all(cancel(x-y) == 0 for x,y in zip(
    pair, [1, h, u-h, (h-1)*u+h, u**2+(1-2*h)*u-h]))
print("Exact pair moments verified: 1, h, u-h, (h-1)u+h, u²+(1-2h)u-h")

# A single small sieve simplifies both ends of the all-radii certificate.
M = 2**25-1
odd = np.ones((M+1)//2, dtype=bool)
odd[0] = False
for p in range(3,isqrt(M)+1,2):
    if odd[p//2]:
        odd[p*p//2::p] = False
ps = 2*np.flatnonzero(odd)+1
def pi(m):
    return 1+int(ps.searchsorted(m,side="right"))

# Independently replace the small-radius modular searches: every term of
# [h+a+2,h+c+1] must be (2c+1)-smooth. Its length exceeds 21c/50.
cap = 2*1200**2+1200-1
lpf = np.zeros(cap+1,dtype=np.int32)
lpf[::2] = 2
for p in ps[:ps.searchsorted(cap,side="right")].tolist():
    lpf[p::p] = p

print("L U | required interval length | longest allowed smooth run")
for L,U in [(46,63),(64,127),(128,255),(256,511),(512,1023),(1024,1200)]:
    lo, hi = 4099, 2*U**2+U-1
    bad = np.flatnonzero(lpf[lo:hi+1] > 2*U+1)
    longest = int(np.diff(np.r_[-1,bad,hi-lo+1]).max())-1
    required = 21*L//50+1
    print(L,U,required,longest,flush=True)
    assert longest < required
assert 2*45**2 < 4097  # h+1<2c²

# A simpler infinite tail: establish 12*pi(m)<=m from m=2^19 on.
# Check up to 2^25-1; the minimum slack occurs at the left endpoint or a prime.
X = 2**19
i = int(ps.searchsorted(X,side="right"))
q = ps[i:]
slacks = q-12*np.arange(i+2,len(ps)+2,dtype=np.int64)
j = int(slacks.argmin())
worst = min((X-12*pi(X),X),(int(slacks[j]),int(q[j])))
assert worst[0] >= 0
print("minimum m-12*pi(m) on [2^19,2^25-1], and attaining m:",worst)

# For m>=2^25 put j=floor(m/2), v=ceil(m/2). Each prime in (v,m]
# divides binom(m,j)<=2^(2j), even for odd m (two equal central terms).
# Each exceeds 2^24, so their number is <=j/12. Induction at v finishes.
# Hence for c>=2^18, s=pi(2c+1) <= (2c+1)/12 < (2/5)*(21c/50) < 2t/5.
assert 125*(2*2**18+1) < 252*2**18
print("c>=2^18: h^(t-s)>c^t>(t-1)! contradicts smoothness marking")

# Only this short transition now needs the block calculation from turn 4.
L, stop, blocks, worst = 32768,2**18,0,None
while L < stop:
    U = min(stop-1,L+L//128-1)
    T, H, s = 21*L//50,int(integer_nthroot(L**5,3)[0]),pi(2*U+1)
    lb = (H**64).bit_length()-1
    ub = (((T+1)//2)**64).bit_length()
    margin = (T-s)*lb-T*ub
    assert T>s and margin>0
    row = (Fraction(margin,64*T),L,U)
    worst = row if worst is None else min(worst,row)
    blocks += 1
    L = U+1
print("transition blocks and least certified bit margin per T:",blocks,worst)
```
