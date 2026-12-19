```python
from itertools import combinations
from collections import Counter
from math import gcd,isqrt
from functools import lru_cache
import base64,zlib,hashlib

def sq(x): return x>=0 and isqrt(x)**2==x
def bm(v): return sum(1<<i for i in v)
def inds(m): return tuple(i for i in range(57) if (m>>i)&1)
def shape(v):
    w=tuple(x-v[0] for x in v)
    g=gcd(*w)
    w=tuple(x//g for x in w)
    return min(w,tuple(w[-1]-x for x in w[::-1]))
def places(w):
    for v in {w,tuple(w[-1]-i for i in w[::-1])}:
        for h in range(1,56//w[-1]+1):
            for j in range(57-h*w[-1]):
                yield bm(j+h*i for i in v)
raw=zlib.decompress(base64.b85decode("c-jrd(Uz(p006*)fPjQTNJL~>O6FRzRIdI1m)$#012PC80tjai1Du1LKtv#>05L#WMi{~jumX|-QjQ46InTI2OkgU2C?PL1Q4v}JCP5`Jm*jt>$|{97D(8wag~b+Zb*40w8kd@EG%GYzH4!!AHK+|0rr-vc9n`zbSXkR!Sz6gbSgiM4?16M(?=tHUbGdd@IVRmkIN%Q09Ed)EgGbhr+84@m=|$<8K8os?+lK5KY8qBILN;a92z7$T7Wp=JEwyc_+Df+Acf@tfcHDGAcc43G?U}kWY%knigt>rA4{1+*&kjA`_Z!<w-2*p(e!%S@>;Q&<yO6hmoC0k^;X}0x(galp5U#Aba(`9kiuw^>M%s?jj%qjRder8YjT5|1c$nyUV%=2wsX9#3O<OzR@FSWZ<$khhM&pdHGZ|*u&*C(1-3;bC3HPeGD}NW=qii4Q_|X1o+!H)w_K5Hv$t}_`79sK>Zu%%LQMOT?;<kzA5b^wL-7gqY7886X<Pv%$d{0a!c1y*W_%&@pQeE1+1kww}7nxt`{4&kU`WJY;v-IY-cip~W`r!C6?Z^2KN=qIW@?7X+;XjKEiy9VvS?cp*Pm4P)eEw764}MnkUdivup6g~_ZMXX43f3=+-)j2m@U`c!Yrnqv{sZ20J-G"))
rank0={(0,*raw[i:i+3]) for i in range(0,len(raw),3)}
quart={m for s in rank0 for m in places(s)}
assert len(quart)==9048
B=tuple(i for i in range(57) if sq(1+24*i)); M=bm(B)
extra=tuple(i for i in range(57) if i not in B)
def digest(ms):
    return hashlib.sha256(b''.join(m.to_bytes(8,'little') for m in sorted(ms))).hexdigest()

# Diagnostic slice of the unrestricted search. Include even the unshifted
# high-overlap masks so the starting population agrees with the log.
pool=[]; initial=0
for n in (10,11,12):
    for v in combinations(B,n):
        s=bm(v)
        ban={m&~M for m in quart if (m&M)&~s==0 and (m&~M).bit_count()<=13-n}
        for t in combinations(extra,13-n):
            initial+=1
            if 0 in ban:continue
            bits=[1<<i for i in t]
            if any(x in ban for x in bits):continue
            if any((x|y) in ban for x,y in combinations(bits,2)):continue
            u=sum(bits)
            if u not in ban:pool.append(s|u)
assert initial==948465
print("High-overlap slice: initial, after all rank-zero quartets, shifted among latter",
      initial,len(pool),sum(m&1 for m in pool),flush=True)

# The bounds checked here are the stated short-length equalities, not a
# uniqueness or rigidity assertion about their maximizers.
bench=[sum(sq(1+24*i) for i in range(n)) for n in range(55)]
bounds={}
for h in range(1,12):
    for r in range(h):
        line=tuple(range(r,57,h))
        for cap in sorted(set(bench[6:])):
            n=min(len(line),max(i for i in range(6,55) if bench[i]==cap))
            if n>cap:
                for j in range(len(line)-n+1):
                    w=bm(line[j:j+n])
                    bounds[w]=min(bounds.get(w,57),cap)
for label,keep in [
    ("short subprogressions through 52, reported caps through 54",
     lambda m:all((m&w).bit_count()<=c for w,c in bounds.items())),
    *[(str(s),lambda m,P=tuple(places(shape(s))):not any(m&w==w for w in P))
      for s in ((0,3,4,10,13),(0,1,3,8,46,51,53,54),(0,1,4,5,6,14),
                (0,6,13,15,16,18),(0,1,12,22,51,53))]]:
    pool=[m for m in pool if keep(m)]
    print("After",label,":",len(pool),"shifted",sum(m&1 for m in pool),flush=True)
print("High-overlap survivors digest",digest(pool))
for m in sorted(pool)[:30]:
    print("High-overlap survivor: benchmark omissions, added indices",inds(M&~m),inds(m&~M))

# For every residual mask compute the exact effect of the stronger, separately
# reported length-52 uniqueness condition. Normalize shapes so that affine
# copies and reflections of the benchmark are not wrongly rejected.
target=shape(tuple(i for i in range(52) if sq(1+24*i)))
def rigidity_ok(m):
    for j in range(6):
        w=tuple(i for i in range(j,j+52) if m&(1<<i))
        if len(w)==12 and shape(w)!=target:return False
    return True
rigid=[m for m in pool if rigidity_ok(m)]
print("Conditional length-52 rigidity survivors",len(rigid),"digest",digest(rigid))
for m in sorted(rigid)[:20]:print("Conditional survivor",inds(m))

# The unrestricted models from the SAT runs are checked against exactly
# the same directly specified exclusions, without any overlap requirement.
models=[(0,1,2,4,7,20,29,30,33,41,42,51,56),
        (0,2,10,13,24,25,27,31,32,38,44,53,54),
        (0,1,2,7,26,29,33,35,40,44,48,51,56)]
for v in models:
    m=bm(v)
    print("Unrestricted model",v,"overlap",(m&M).bit_count(),
          "blocked quartets",sum(w&m==w for w in quart),
          "short-cap violations",sum((m&w).bit_count()>c for w,c in bounds.items()),
          "length-52 rigidity passes",rigidity_ok(m))
```
