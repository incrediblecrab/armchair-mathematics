```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from math import isqrt
from pathlib import Path
import importlib.util
import shutil

# Integral coordinates for sqrt(8) times the Leech lattice.
# Coordinate 23 is infinity; coordinate 0 is the extra point fixed by M22.
poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
code = {0}
for j in range(12):
    code |= {x ^ (poly << j) for x in code}
code = [x | ((x.bit_count() & 1) << 23) for x in code]
assert Counter(x.bit_count() for x in code) == {0:1, 8:759, 12:2576, 16:759, 24:1}

# Turn 2 class representatives, M22-class sizes, and numbers of fixed
# finite coordinates. M23 masses include the three fixed-point-free
# rational classes from their computed cyclic-subgroup normalizers.
data = [
("000102030405060708090a0b0c0d0e0f10111213141516",1,23),
("0003020104060510081516130c0d120f07140e0b11090a",1155,7),
("000b1605060a0e07010f03080c0d041009121311021514",12320,5),
("000d09130703101408020412160c0e11060b0f150a0501",13860,3),
("000c110b13160d10020109060a030e08070f1512140405",27720,3),
("001114130b1207061610040a010205080e0c15030f090d",36960,1),
("000c111501060b030912050813100f14020e040a160d07",40320,1),
("0012100f0c0e0414070815111302030b010d05090a1606",40320,1),
("00070411140e0a0b030f06081316120c150d0209100501",55440,1),
("000d05010c08031606150b0e1402131110090a070f0412",63360,2),
("001412111007020913040c0a0816060f0115030d050e0b",63360,2),
("0008160e090f1106021512010d050413100a070c14030b",88704,3)]
F = Fraction
rows = [(h,F(s,443520),F(s,443520*f)) for h,s,f in data]
rows += [(h,F(0),w) for h,w in [
    ("0a0d0f160902050e06141208000c15130701040b101103",F(1,7)),
    ("11140f120a0816150113100503090c070204000d0b060e",F(2,15)),
    ("02001305100e07010a0d1511160612140f040b0c080903",F(2,23))]]
assert sum(w for _,w,_ in rows) == sum(w for _,_,w in rows) == 1

def cycles(p):
    left = set(range(len(p)))
    out = []
    while left:
        j = min(left)
        c = []
        while j in left:
            left.remove(j)
            c.append(j)
            j = p[j]
        out.append(sum(1 << i for i in c))
    return out

# G/H is an orbit of norm-8 vectors z. In unscaled coordinates let
# w=(1^23,5), v=(1^23,-3), and a=w with entries a[23]=1, a[0]=-3.
# Co2 fixes v and requires v.z=-24; Co3 fixes w and requires w.z=40.
# McL fixes (w,a) and requires both w.z=40 and a.z=8.
def fixed_vectors(p, action):
    special = (23,0) if action == "McL" else (23,)
    cm = cycles(p)
    assert all(1 << i in cm for i in special)
    tail = [c for c in cm if c not in {1 << i for i in special}]
    pats = Counter()
    for b in code:
        if all((c & b) in (0,c) for c in cm):
            bits = tuple((b >> i) & 1 for i in special)
            tailbits = tuple(sorted(((c.bit_count(),int(bool(b & c))) for c in tail),
                                    reverse=True))
            pats[bits,tailbits] += 1

    @lru_cache(None)
    def count(t, e, s):
        if not t:
            return int(e == 0 and s == 0)
        if e < 0 or s*s > e*sum(d for d,_ in t):
            return 0
        d,r = t[0]
        bound = isqrt(e//d)
        return sum(count(t[1:], e-d*x*x, s-d*x)
                   for x in range(-bound+(r+bound)%4,bound+1,4))

    total = 0
    for (bits,t),mult in pats.items():
        for m in (0,1):
            tr = tuple((d,m+2*b) for d,b in t)
            for x in range(-8,9):
                if x%4 != m+2*bits[0]:
                    continue
                S = -24+4*x if action == "Co2" else 40-4*x
                if S%8 != 4*m:
                    continue
                if action == "McL":
                    y = (S-8)//4
                    if y%4 != m+2*bits[1]:
                        continue
                    total += mult*count(tr,64-x*x-y*y,S-x-y)
                else:
                    total += mult*count(tr,64-x*x,S-x)
    count.cache_clear()
    return total

orders = {"Co2":42305421312000, "Co3":495766656000, "McL":898128000}
acc = dict.fromkeys(orders,F(0))
for i,(hx,w22,w23) in enumerate(rows):
    p = tuple(bytes.fromhex(hx))+(23,)
    fixes = {}
    for g,N in orders.items():
        weight = w22 if g=="McL" else w23
        if not weight:
            continue
        fx = fixed_vectors(p,g)
        if i==0:
            assert fx == N//(443520 if g=="McL" else 10200960), (g,fx)
        assert fx > 0
        acc[g] += weight/fx
        fixes[g] = fx
    print("row",i,"fixes",fixes,flush=True)
for g,N in orders.items():
    delta = 1-acc[g]
    D = N*delta
    assert D.denominator == 1
    print(g, "|G|",N,"D",D,"delta",delta,"margin",325*D-89*N)

print("Other installed algebra backends:",
      {s:shutil.which(s) for s in ("magma","julia","Singular","gap4","kbmag","ace")},
      {s:bool(importlib.util.find_spec(s)) for s in ("gappy","sage","juliacall","cypari2")})
for d in ("/usr/share/gap","/usr/share/sagemath","/usr/share/pari",
          "/usr/local/share/gap","/opt/gap","/opt/sagemath"):
    if Path(d).is_dir():
        print("Installed algebra data directory:",d)
```
