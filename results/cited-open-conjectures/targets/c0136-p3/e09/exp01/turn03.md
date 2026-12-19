```python
from collections import Counter
from fractions import Fraction
from math import comb, factorial, gcd, prod
from pathlib import Path
import struct

work = Path("dvv22-qo32g6uq")
g, W, B = 22, 63, 5**19
M = B**3
H = 24**g * factorial(g)
odd = [prod(range(1, 2*a+2, 2)) for a in range(65)]

def v5(x):
    assert x
    v = 0
    while x % 5 == 0:
        x //= 5
        v += 1
    return v

vw = [v5(d) for d in odd]
vp = {5**i:i for i in range(20)}
limb = struct.Struct("=QQQ")

# Independent partition counts, not using the rank or traversal from the DVV code.
cnt = [[0]*64 for _ in range(64)]
cnt[0][0] = 1
for d in range(1,64):
    for w in range(d,64):
        for n in range(1,w+1):
            cnt[w][n] += cnt[w-d][n-1]

# Reconstruct all two-point values independently by Dijkgraaf's formula.
b = [Fraction(0) for _ in range(3*g+1)]
for j in range(g+1):
    m = g-j
    den = 24**m * factorial(m) * 4**j * odd[j]
    for i in range(m+1):
        for t in range(j+1):
            b[3*i+j+t] += Fraction(comb(m,i)*comb(j,t), den)
two = []
for c in b[:-1]:
    two.append(c - (two[-1] if two else 0))
assert two[-1] == b[-1] and two == two[::-1]

seen, equal, lower, upper, zeros = (Counter() for _ in range(5))
excess, witnesses = [], []
examples = {}
record = bytearray(64)
data = (work/"w63.bin").read_bytes()
assert len(data) == limb.size * sum(cnt[W])
entries = limb.iter_unpack(data)

def examine(rem, lo, pos, s):
    record[pos] = rem + 1
    n = pos + 1
    vC = s + vw[rem+1]
    x,y,z = next(entries)
    assert max(x,y,z) < B
    if x:
        vN = vp[gcd(x,B)]
    elif y:
        vN = 19 + vp[gcd(y,B)]
    elif z:
        vN = 38 + vp[gcd(z,B)]
    else:
        vN = 57
        zeros[n] += 1
    e = max(0, vC-vN)
    seen[n] += 1
    upper[n] = max(upper[n],e)
    if vN != 57:
        lower[n] = max(lower[n],e)
    if e >= 11:
        assert vN < 57
        if e > 11 or n not in examples:
            a = tuple(record[:n])
            C = H * prod(odd[t] for t in a)
            Nmod = x+B*(y+B*z)
            unit = (Nmod//5**vN * pow(C//5**vC,-1,5)) % 5
            item = (a,vC,vN,unit,Nmod)
            if e > 11:
                if len(excess)<10:
                    excess.append(item)
            else:
                examples[n] = item
        if e == 11:
            equal[n] += 1
            if n<=12:
                a = tuple(record[:n])
                witnesses.append((n,len(set(a)),a))
    if n==2:
        a,d = record[:2]
        N = two[a]*H*odd[a]*odd[d]
        assert N.denominator==1 and N%M == x+B*(y+B*z)
    for t in range(rem//2,lo-1,-1):
        record[pos] = t+1
        examine(rem-t,t,n,s+vw[t+1])

examine(W,1,0,v5(H))
assert next(entries,None) is None
assert all(seen[n]==cnt[W][n] for n in range(1,64))
print("Verified all",sum(seen.values()),"tuples, including",
      sum(v for n,v in seen.items() if n%5==2),"targets; all 31 two-point residues agree.")
print("Length: (count, certified lower and upper bounds on sector maximum, number attaining 11)")
for n in range(2,64,5):
    print(n,(seen[n],lower[n],upper[n],equal[n]))
print("Genus-wide maximum interval:",max(lower.values()),max(upper.values()))
print("Equality counts, targets and all:",sum(v for n,v in equal.items() if n%5==2),sum(equal.values()))
print("First excess certificates (tuple,vC,vN,unit,N mod 5^57):",excess)
if examples:
    print("First equality witness at shortest length:",examples[min(examples)])
if witnesses:
    print("Simple equality witnesses:",sorted(witnesses)[:5])
```
