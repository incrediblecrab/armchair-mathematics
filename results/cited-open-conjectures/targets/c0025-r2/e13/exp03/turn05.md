```python
from pathlib import Path
from shutil import which
from fractions import Fraction as Q
from itertools import product
from math import gcd
import subprocess
import sys
import numpy as np

# Try non-PATH GAP installations as well. If the fusion is available,
# compute the full certificate, not just the missed semisimple fibres.
gap = which("gap") or which("gap4")
if not gap:
    import os
    for root in (Path("/usr/lib/gap"), Path("/usr/local/lib/gap"),
                 Path("/usr/share/gap"), Path("/usr/local/share/gap"),
                 Path("/opt/gap"), Path(sys.prefix) / "lib/gap"):
        for pat in ("gap", "bin/gap.sh", "bin/*/gap"):
            for p in root.glob(pat):
                if p.is_file() and os.access(p, os.X_OK):
                    gap = str(p)
                    break
            if gap:
                break
        if gap:
            break

if gap:
    result = subprocess.run([gap, "-q", "-b", "-T"], text=True, timeout=160,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, input=r'''
run:=function()
local h,g,a,f,k,o,oa,t,outer,squares,j,m,fs,b,i,hit,miss,d,c;
if LoadPackage("ctbllib")=fail then Print("CTblLib unavailable\n");return;fi;
h:=CharacterTable("F4(2)");g:=CharacterTable("2E6(2)");
a:=CharacterTable("2E6(2).2");if fail in [h,g,a] then return;fi;
k:=GetFusionMap(g,a);if k=fail then return;fi;
o:=OrdersClassRepresentatives(g);oa:=OrdersClassRepresentatives(a);
outer:=Difference([1..Length(oa)],Set(k));
t:=Filtered(outer,j->oa[j]=2 and SizesCentralizers(a)[j]=2*Size(h));
if Length(t)<>1 then return;fi;t:=t[1];squares:=[];
for j in outer do
 m:=oa[j]/2;
 if m mod 2=1 and ((m=1 and j=t) or (m>1 and PowerMap(a,m)[j]=t)) then
   AddSet(squares,PowerMap(a,2)[j]);
 fi;
od;
fs:=[];f:=GetFusionMap(h,g);
if f<>fail then Add(fs,Set(f));fi;
b:=GetFusionMap(h,a);
if b<>fail then Add(fs,Filtered([1..Length(k)],i->k[i] in b));fi;
# A stored fusion of 2 x F4(2) into A is an embedding-specific
# alternative: check that its central involution is precisely t.
if HasMaxes(a) then
 for j in Maxes(a) do
   c:=CharacterTable(j);
   if c<>fail and Size(c)=2*Size(h) then
     b:=GetFusionMap(c,a);
     if b<>fail and ForAny([1..Length(b)],i->SizesCentralizers(c)[i]=Size(c)
                                            and b[i]=t) then
       Add(fs,Filtered([1..Length(k)],i->k[i] in b));
     fi;
   fi;
 od;
fi;
for hit in Set(fs) do
 if Filtered(hit,i->o[i] mod 2=1)=Filtered([1..Length(k)],i->k[i] in squares)
    and ForAll(hit,i->Number(k,j->j=k[i])=1) then
   miss:=Difference([1..Length(k)],hit);
   d:=Sum(SizesConjugacyClasses(g){miss});
   Print("Full fusion certificate: missed=",miss,"; D=",d,"; delta=",d/Size(g),
         "; 325D-89|G|=",325*d-89*Size(g),"\n");
 fi;
od;
end;;run();QUIT;
''')
    print(result.stdout, flush=True)
else:
    print("No local GAP executable found in the additional installation paths.")

# Resolve an even-order fibre for which the odd part DOES hit F4.
# Find an F4-rational order-9 class whose E6 root centralizer is A1 x A1.
I = np.eye(6, dtype=np.int64)
C = 2*I.copy()
for i,j in [(0,1),(1,2),(2,3),(3,4),(2,5)]:
    C[i,j] = C[j,i] = -1
S = []
for i in range(6):
    a = I.copy()
    a[i] -= C[i]
    S.append(a)
graph = [4,3,2,1,0,5]
blocks = [(0,4),(1,3),(2,),(5,)]
U = np.array([[int(i in b) for b in blocks] for i in range(6)])
Fgens = []
for b in blocks:
    a = I.copy()
    for i in b:
        a = a @ S[i]
    Fgens.append((a @ U)[[v[0] for v in blocks]])
roots = [I[0].copy()]
seen = {tuple(roots[0])}
for r in roots:
    for i in range(6):
        x = r.copy()
        x[i] -= r @ C[i]
        if tuple(x) not in seen:
            seen.add(tuple(x))
            roots.append(x)
roots = np.array(roots)
assert len(roots) == 72

seen = set()
witness = None
for p in product(range(9), repeat=4):
    if p in seen:
        continue
    orbit = [np.array(p)]
    seen.add(p)
    for x in orbit:
        for a in Fgens:
            y = (a @ x) % 9
            if tuple(y) not in seen:
                seen.add(tuple(y))
                orbit.append(y)
    if not any(np.array_equal(x, (2*orbit[0])%9) for x in orbit):
        continue
    v = U @ orbit[0]
    if gcd(9, *map(int,C@v)) != 1:
        continue
    rr = roots[(roots @ C @ v)%9 == 0]
    if len(rr) != 4:
        continue
    pos = rr[np.all(rr>=0, axis=1)]
    assert len(pos)==2 and pos[0] @ C @ pos[1] == 0
    assert np.array_equal(pos[0][graph],pos[1])
    witness = (tuple(map(int,v)),pos.tolist())
    break
assert witness
print("Order-9 cocharacter numerator (denominator 9), two positive roots:",witness)

# From run 3 this is the unique order-9 fibre with four roots:
# |C_G(s)|=324. Frobenius cannot exchange the two A1 factors:
# that would give SL2(4) in C_G(s), whereas 5 does not divide 324.
# The factors have trivial centre in characteristic 2 and supply S3 x S3.
# The quotient has odd order 9, so every unipotent is in this product.
# The graph involution exchanges factors, so H meets the double-support
# involution class but neither single-support class. All nine elements
# of double support are conjugate already in the product.
ucount = {k:sum((3 if a else 1)*(3 if b else 1)
                 for a,b in product((0,1), repeat=2) if a+b==k)
          for k in range(3)}
assert ucount == {0:1,1:6,2:9}
G = 76532479683774853939200
extra = Q(ucount[1],324)
lower = Q(2518,7315) + extra
print("Single-support order-18 derangements: count", G*extra,
      "proportion",extra)
print("All-order certified lower bound:",lower,
      "; D >=",G*lower,"; 325D-89|G| >=",G*(325*lower-89))
print("This lower bound is not the full derangement count.")
```
