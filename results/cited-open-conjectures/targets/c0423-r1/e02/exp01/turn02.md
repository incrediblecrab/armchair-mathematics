```python
from math import isqrt, prod
from collections import namedtuple
import numpy as np
from sympy import factorint, primerange, isprime
from sympy.ntheory.modular import crt

# Exhaust the proposed families in a common interval, rather than taking
# the first K primes of each progression.
LOW, HIGH = 1_000_000, 25_000_000
T = 20*HIGH + 2
ys = (7, 11, 19, 23, 31, 43)
ds = (1, 11, 21)

# Independently compute r_2(m)/4 for every residue that can occur as
# m=t-25w², t=22 mod 80. Neither coordinate can be zero modulo 5.
residues = sorted({(22-25*w*w) % 80 for w in range(16)})
slot = {r:i for i,r in enumerate(residues)}
assert len(slot) == 4 and 2*isqrt(T//2)+1 < 65536
tab = np.zeros(4*(T//80+1), dtype=np.uint16)
rs = [r for r in range(40) if r%5 in (1,4)]
v2 = {r:np.arange(r, isqrt(T)+1, 40, dtype=np.int32)**2 for r in rs}
partners = {a:[(r,slot[(a*a+r*r)%80]) for r in rs if (a*a+r*r)%80 in slot] for a in rs}
for u in range(1, isqrt(T//2)+1):
    if u%5 not in (1,4):
        continue
    s = u*u
    if 2*s%80 in slot:
        tab[4*(2*s//80)+slot[2*s%80]] += 1
    vmax = isqrt(T-s)
    for r,j in partners[u%40]:
        vs = v2[r][(u-r)//40+1:(vmax-r)//40+1]  # u < v
        tab[4*((s+vs)//80)+j] += 2

def divisor_count(m):
    fs = factorint(m)
    if any(q%4 == 3 and e%2 for q,e in fs.items()):
        return 0
    return prod(e+1 for q,e in fs.items() if q%4 == 1)

wvec = np.arange(isqrt(T)//5+1, dtype=np.int32)
diff = 22-25*wvec*wvec
offset = 4*(diff//80) + np.array([slot[int(r)] for r in diff%80], dtype=np.int32)
for t in (22, 20178502, 35869702):
    W = isqrt(t)//5
    cc = tab[4*(t//80)+offset[:W+1]]
    assert list(cc) == [divisor_count(t-25*w*w) for w in range(W+1)]
print("Two-square table checked; starting complete progression scan.", flush=True)

def primes_in_ap(a, step, lo, hi):
    p0 = lo + (a-lo)%step
    length = max(0,(hi-p0)//step+1)
    keep = bytearray(b'\x01')*length
    assert p0 > isqrt(hi)
    for q in primerange(2,isqrt(hi)+1):
        if step%q == 0:
            assert p0%q
            continue
        i = (-p0*pow(step,-1,q))%q
        if i < length:
            keep[i::q] = b'\x00'*((length-1-i)//q+1)
    return (p0+i*step for i,b in enumerate(keep) if b)

Row = namedtuple("Row","n d p t W successful_w rf first_w")
stats = {}
ext = {}
def update(row):
    if "min_rf" not in ext or row.rf < ext["min_rf"].rf:
        ext["min_rf"] = row
    if "max_first" not in ext or row.first_w > ext["max_first"].first_w:
        ext["max_first"] = row
    other = ext.get("min_hit_fraction")
    if other is None or row.successful_w*(other.W+1) < other.successful_w*(row.W+1):
        ext["min_hit_fraction"] = row

for d in ds:
    base = [q for q in (3,7) if d%q]
    a,step = map(int,crt([40,*base],[11*pow(d,-1,40)%40,*(pow(2*d,-1,q) for q in base)]))
    lo,hi = (10*LOW+1)//d+1, (10*HIGH+1)//d
    for p in primes_in_ap(a,step,lo,hi):
        t = 2*d*p
        n = (t-2)//20
        assert t == 20*n+2 and LOW < n <= HIGH and t%80 == 22
        W = isqrt(t)//5
        c = tab[4*(t//80)+offset[:W+1]]
        assert c[0] == 0
        H = int(np.count_nonzero(c))
        if not H:
            cert = []
            for w in range(W+1):
                fs = factorint(t-25*w*w)
                q = min(q for q,e in fs.items() if q%4 == 3 and e%2)
                assert isprime(q)
                cert.append(int(q))
            print("GAP n,d,p,t,W; blocking primes indexed by w:", n,d,p,t,W,cert,flush=True)
            raise SystemExit
        R = 8*int(c.sum(dtype=np.uint64))
        first = int(np.argmax(c != 0))
        row = Row(n,d,p,t,W,H,R,first)
        update(row)
        for y in ys:
            if y > 7 and d%y and t%y != 1:
                break
            key = (y,d)
            if key not in stats:
                stats[key] = [0,0,0,R,first]
            b = stats[key]
            b[0] += 1
            b[1] += W+1
            b[2] += H
            b[3] = min(b[3],R)
            b[4] = max(b[4],first)
    print("finished d =",d,flush=True)

print("y d targets total_nonnegative_w successful_w min_rf longest_blocked_prefix_length")
for y in ys:
    for d in ds:
        print(y,d,*stats.get((y,d),[0,0,0,None,None]))
print("distinct targets:",sum(stats[7,d][0] for d in ds))

for label,row in ext.items():
    n,d,p,t,W,H,R,w = row
    counts = [divisor_count(t-25*i*i) for i in range(W+1)]
    assert isprime(p) and R == 8*sum(counts)-4*counts[0]
    assert H == sum(v>0 for v in counts) and w == next(i for i,v in enumerate(counts) if v)
    m = t-25*w*w
    for u in range(isqrt(m//2)+1):
        v = isqrt(m-u*u)
        if u*u+v*v == m:
            break
    else:
        raise AssertionError("missing witness")
    if u%2 == 0:
        u,v = v,u
    if u%5 != 1:
        u = -u
    if v%5 != 1:
        v = -v
    x,y,z = (u-1)//10,(v+5*w-1)//10,(v-5*w-1)//10
    assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
    print(label,row,"f witness",(u,v,w),"P witness",(x,y,z),flush=True)
```
