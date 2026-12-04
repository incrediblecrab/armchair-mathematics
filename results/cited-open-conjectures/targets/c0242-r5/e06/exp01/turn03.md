```python
from base64 import b85decode
from zlib import decompress
from hashlib import sha256
from math import isqrt
from itertools import product
from collections import Counter, defaultdict
from struct import pack

record = b"c-qxhQ4Yl*2%EtD&-~srF`9@2(Jtd#rPNyRx|&Fipb`lYC6hH5*NEby0g^-2DfLks2}F0vJK-CLW8ckHbr{!*Xu86%k@d?2cxLpVOb=$9CoJ&U(TPMEV}+1bJMaO^s+E(U{M%FY$gXDl-{f>BS1N}eDQ}EX$1XWoZW|`x8$9Gk+%)$oaxAvYaeaenA-|=raWA56bD*nYRI}B1ayeT}cil+2JTqAKe#Blo<#)e_U;#oTGs)iPPi~&+IEBXkZom<il-XvM+$cPY*MS5sYF0iTs(PFV{~!M!secjd"
depth = decompress(b85decode(record))
assert sha256(depth).hexdigest() == "a8cbdc19cd9f8bc171a1f7b1879a415565be241d6fe1005f03c8eebf82c4b8e2"
n, last = 8203, 4098
P = [p for p in range(n, n//2, -1) if all(p % i for i in range(2, isqrt(p)+1))]
first_empty_prime = [0]*len(depth)
fallback = []
for t in range(13, last+1):
    ps = [p for p in P if p <= n-t]
    first_empty_prime[t] = (ps+[8209])[depth[t]-1]
    if first_empty_prime[t] == 8209:
        fallback.append((t, ps))
print("first-empty-prime record (4102 little-endian uint16s, 0=seed), sha256:",
      sha256(b"".join(pack("<H", p) for p in first_empty_prime)).hexdigest())
print("indices reaching end of descending prime list:", fallback, flush=True)

B = [1]
for k in range(n//2):
    B.append(-B[-1]*(n-k)//(k+1))
C = [b*(n-2*k)**2 for k,b in enumerate(B)]
T = (-1,0,1)

def join(t, rows, end, p):
    oldlen = len(rows[0])
    start = t + oldlen
    cut = (start+end+1)//2
    def sums(v, pos):
        return (sum(x*(B[pos+j]%p) for j,x in enumerate(v))%p,
                sum(x*(C[pos+j]%p) for j,x in enumerate(v))%p)
    right = defaultdict(list)
    for v in product(T, repeat=end+1-cut):
        right[sums(v,cut)].append(v)
    out = []
    for row in rows:
        a,b = sums(row,t)
        for u in product(T, repeat=cut-start):
            c,d = sums(u,start)
            for v in right.get(((-a-c)%p,(-b-d)%p), ()):
                out.append(row+u+v)
    return out

total = Counter()
for t,ps in fallback:
    rows = [(1,)]
    for p in ps:
        rows = join(t, rows, min(n-p,last), p)
        assert rows, (t,p)
    stats = Counter()
    for row in rows:
        k = t+len(row)
        s = sum(x*w for x,w in zip(row,B[t:k]))
        u = sum(x*w for x,w in zip(row,C[t:k]))
        for tail in product(T, repeat=last+1-k):
            m0 = s + sum(x*w for x,w in zip(tail,B[k:last+1]))
            m2 = u + sum(x*w for x,w in zip(tail,C[k:last+1]))
            stats["checked"] += 1
            stats["M0_zero"] += (m0 == 0)
            stats["centered_M2_zero"] += (m2 == 0)
            stats["both_zero"] += (m0 == 0 and m2 == 0)
            assert m0 % 8209 or m2 % 8209, (t,row,tail)
    total.update(stats)
    print("t", t, "last-prime prefixes", len(rows), "exact completions", dict(stats))
print("total exact completions after exhausting specified primes:", dict(total))
print("strict descending-prime empty-join histogram:",
      sorted(Counter(depth[t] for t in range(13,last+1) if first_empty_prime[t]!=8209).items()))
```
