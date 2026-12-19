```python
from fractions import Fraction
from itertools import product, combinations
from math import prod
from pathlib import Path
import shutil
import subprocess
import tempfile
import numpy as np

G = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
H = 2**16 * prod(2**d - 1 for d in (2, 4, 6, 8))
assert G == 69888 * H
print("orders G,H and index:", G, H, G//H, flush=True)

gap = shutil.which("gap")
if gap:
    script = r'''
if LoadPackage("ctbllib") <> fail then
  g := CharacterTable("F4(2)");; h := CharacterTable("S8(2)");;
  if g <> fail and h <> fail then
    Print("tables: ",Identifier(h)," -> ",Identifier(g),"\n");
    Print("maximal subgroup names: ",Maxes(g),"\n");
    for r in ComputedClassFusions(h) do
      if r.name = Identifier(g) then
        Print("stored fusion record: ",r,"\n");
        c := SizesCentralizers(g);; b := SizesCentralizers(h);;
        f := List(c,x->0);;
        for i in [1..Length(b)] do
          j := r.map[i];; f[j] := f[j]+c[j]/b[i];;
        od;
        z := Filtered([1..Length(c)],i->f[i]=0);;
        if f[1]<>69888 or not ForAll(f,IsInt) or
           Sum([1..Length(c)],i->f[i]/c[i])<>1 then
          Error("invalid fixed-point character");
        fi;
        d := Sum(z,i->Size(g)/c[i]);;
        Print("omitted (label,centralizer): ",
              List(z,i->[ClassNames(g)[i],c[i]]),"\n");
        Print("identity, D, delta, signed comparison: ",
              [f[1],d,d/Size(g),325*d-89*Size(g)],"\n");
      fi;
    od;
  fi;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b"], input=script, text=True,
                            capture_output=True, timeout=70)
    print(result.stdout, result.stderr, flush=True)
else:
    print("GAP not on PATH; constructing the actual coset action.", flush=True)

# The 26-dimensional short-root ideal in the F4 Chevalley algebra over F2.
# Roots are stored at twice their usual coordinates. The final two basis
# vectors are the coroots 2e_1 and (1,1,1,1), reduced modulo 2.
axis = [tuple(s*2*(j == i) for j in range(4))
        for i in range(4) for s in (1, -1)]
short = axis + list(product((1, -1), repeat=4))
long = [tuple(2*(s*(k == i) + t*(k == j)) for k in range(4))
        for i,j in combinations(range(4), 2) for s,t in product((1,-1), repeat=2)]
roots = short + long
idx = {a:i for i,a in enumerate(short)}
A, B = 1 << 24, 1 << 25

def root_matrix(a):
    cols = [1 << i for i in range(26)]
    for i,b in enumerate(short):
        if all(x == -y for x,y in zip(a,b)):
            coroot = A if a in axis else B ^ (A if a.count(-1)%2 else 0)
            cols[i] ^= coroot ^ (1 << idx[a])
        else:
            c = tuple(x+y for x,y in zip(a,b))
            if c in idx:
                cols[i] ^= 1 << idx[c]
    if a in idx:
        if a[0] % 2:
            cols[24] ^= 1 << idx[a]
        if (sum(a)//2) % 2:
            cols[25] ^= 1 << idx[a]
    return cols

def image(cols, v):
    w = 0
    while v:
        t = v & -v
        w ^= cols[t.bit_length()-1]
        v ^= t
    return w

def compose(l, r):
    return [image(l, x) for x in r]

def lut(cols):
    t = np.zeros((4,256), dtype=np.uint32)
    for k in range(4):
        for j in range(min(8,len(cols)-8*k)):
            t[k, 1<<j:2<<j] = t[k, :1<<j] ^ cols[8*k+j]
    return t

def apply_batch(t, x):
    return (t[0,x&255] ^ t[1,(x>>8)&255] ^
            t[2,(x>>16)&255] ^ t[3,(x>>24)&255])

mats = {a:root_matrix(a) for a in roots}
ident = [1 << i for i in range(26)]
assert all(compose(m,m) == ident for m in mats.values())
simple = [(0,2,-2,0), (0,0,2,-2), (0,0,0,2), (1,-1,-1,-1)]
generators = simple + [tuple(-x for x in a) for a in simple]
tables = [lut(mats[a]) for a in generators]
omega = np.array([A], dtype=np.uint32)
while True:
    before = len(omega)
    for t in tables:
        omega = np.union1d(omega, apply_batch(t, omega))
    if before == len(omega):
        break
assert len(omega) == 69888
assert all(image(mats[a], A) == A for a in long + axis)
print("actual orbit of the B4-fixed coroot:", len(omega), flush=True)

# Pair the B4 generators with their natural Sp8 matrices. The exceptional
# isogeny sends a short axis root to a symplectic transvection and a long
# root to the short C4 root on the corresponding two axes.
def pairing(v,w):
    return ((v & (((w & 15)<<4) | (w>>4))).bit_count() & 1)

def natural(a):
    u = [1 << (i + 4*(x < 0)) for i,x in enumerate(a) if x]
    if len(u) == 1:
        v, = u
        return [x ^ (v if pairing(v,x) else 0) for x in (1<<i for i in range(8))]
    v,w = u
    return [x ^ (v if pairing(w,x) else 0) ^ (w if pairing(v,x) else 0)
            for x in (1<<i for i in range(8))]

pairs = [(natural(a), mats[a]) for a in long + axis]
trans = {1:mats[axis[0]]}
queue = [1]
for v in queue:
    for n,m in pairs:
        w = image(n,v)
        if w not in trans:
            trans[w] = compose(m,compose(trans[v],m))
            queue.append(w)
assert len(trans) == 255
assert all(compose(m,compose(trans[v],m)) == trans[image(n,v)]
           for v in trans for n,m in pairs)
print("symplectic transvections lifted and conjugation-checked:",len(trans))

workspace = Path(tempfile.mkdtemp(prefix="f4b4-", dir="."))
path = workspace/"action.npz"
np.savez_compressed(path, omega=omega,
                    trans=np.array([ident]+[trans[i] for i in range(1,256)],
                                   dtype=np.uint32))
print("generated action data:", path)
```
