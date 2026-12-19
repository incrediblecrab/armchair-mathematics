```python
from collections import Counter, deque
from pathlib import Path
from shutil import which
from subprocess import run, TimeoutExpired
from tempfile import NamedTemporaryFile
from fractions import Fraction
import numpy as np

N = 495766656000
gap = which("gap")
print("GAP:", bool(gap), flush=True)

if gap:
    program = r'''
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("Co3");;
  if t <> fail then
    n := Size(t);; s := SizesConjugacyClasses(t);;
    c := SizesCentralizers(t);; names := ClassNames(t);;
    if n <> 495766656000 or Sum(s) <> n or
       not ForAll([1..Length(s)], j -> s[j]*c[j]=n) then
      Error("invalid Co3 class sizes");
    fi;
    if MatScalarProducts(t,Irr(t),Irr(t)) <> IdentityMat(Length(s)) then
      Error("Co3 character orthogonality failed");
    fi;
    maxes := Maxes(t);;
    Print("CTblLib maximal subgroup list: ",maxes,"\n");
    best := n+1;;
    for i in [1..Length(maxes)] do
      h := CharacterTable(maxes[i]);
      if h=fail then
        Print("UNTESTED ",i," ",maxes[i]," (no subgroup table)\n");
        continue;
      fi;
      f := GetFusionMap(h,t);
      if f=fail then
        Print("UNTESTED ",i," ",maxes[i]," index ",n/Size(h),
              " (no stored embedding fusion)\n");
        continue;
      fi;
      sh := SizesConjugacyClasses(h);;
      ch := SizesCentralizers(h);;
      if Sum(sh)<>Size(h) or Length(f)<>Length(sh) or
         not ForAll([1..Length(f)], j ->
           sh[j]*ch[j]=Size(h) and c[f[j]] mod ch[j]=0 and
           OrdersClassRepresentatives(h)[j]=OrdersClassRepresentatives(t)[f[j]]) then
        Error("invalid subgroup class data");
      fi;
      mass := List(s,x->0);;
      for j in [1..Length(f)] do mass[f[j]]:=mass[f[j]]+sh[j]; od;
      fix := List([1..Length(s)],j->c[j]*mass[j]/Size(h));;
      if not ForAll(fix,IsInt) or fix[1]<>n/Size(h) or
         Sum([1..Length(s)],j->s[j]*fix[j])<>n then
        Error("coset fixed-point count failed");
      fi;
      omit := Filtered([1..Length(s)],j->fix[j]=0);;
      d := Sum(s{omit});;
      Print("MAX ",i," ",maxes[i]," index=",fix[1]," D=",d,
            " delta=",d/n," 325D-89N=",325*d-89*n,"\n");
      if d<=best then
        best:=d;
        Print("CERT ",maxes[i]," omitted [class,centralizer]=",
              List(omit,j->[names[j],c[j]]),"\n");
      fi;
    od;
  fi;
fi;
QUIT_GAP(0);
'''
    try:
        proc = run([gap, "-q", "-b", "-T", "-x", "2000"], input=program,
                   text=True, capture_output=True, timeout=100)
        print(proc.stdout, proc.stderr, flush=True)
    except TimeoutExpired as exc:
        print("GAP timed out; partial output:", exc.stdout, flush=True)

# Offline permutation model. The first 23 equiangular lines form a basis;
# the other 253 are indexed by the heptads of the binary Golay code.
from sympy.combinatorics import Permutation, PermutationGroup

poly = sum(1 << i for i in (0, 1, 5, 6, 7, 9, 11))
code = [0]
for j in range(12):
    code += [x ^ (poly << j) for x in code]
blocks = sorted(x for x in code if x.bit_count() == 7)
assert len(set(code)) == 4096 and len(blocks) == 253
block_id = {b: i + 23 for i, b in enumerate(blocks)}
P = np.array([[1 - 2*((b >> j) & 1) for j in range(23)] for b in blocks],
             dtype=np.int16)
gram = np.ones((276, 276), dtype=np.int16)
gram[:23, 23:], gram[23:, :23] = P.T, P
gram[23:, 23:] = (P @ P.T - 3) // 4
np.fill_diagonal(gram, 5)
assert set(np.unique(gram)) == {-1, 1, 5}
assert np.array_equal(gram @ gram, 60 * gram)

def bits(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def affine(a, b):
    p = [(a*j+b) % 23 for j in range(23)]
    images = [sum(1 << p[j] for j in bits(h)) for h in blocks]
    if all(h in block_id for h in images):
        return p + [block_id[h] for h in images]

shift = affine(1, 1)
multipliers = [a for a in range(1, 23) if affine(a, 0) is not None]
assert len(multipliers) == 11 and 2 in multipliers
# The shift fixes a unique real axis in the 23-dimensional representation.
# Absolute inner products with the sum of the 23 basis vectors distinguish
# the basis from the heptads. Thus its normalizer acts affinely on the basis.
assert set(abs(gram[:23].sum(axis=0)[:23])) == {27}
assert set(abs(gram[:23].sum(axis=0)[23:])) == {9}
normalizer = 23 * len(multipliers)
print("order-23 certificate: normalizer", normalizer, "centralizer", 23,
      "number of elements", (N//normalizer)*22,
      "mass", Fraction(22, normalizer), flush=True)

def adjacency(a):
    return [int.from_bytes(row.tobytes(), "little")
            for row in np.packbits(a, axis=1, bitorder="little")]

def transporter(A, B, initial):
    def split(cell, adj, splitter):
        bins = {}
        for v in bits(cell):
            k = (adj[v] & splitter).bit_count()
            bins[k] = bins.get(k, 0) | (1 << v)
        return bins

    def search(cells, queue):
        while queue:
            u, v = queue.popleft()
            new = []
            for x, y in cells:
                if x.bit_count() == 1:
                    new.append((x, y))
                    continue
                l, r = split(x, A, u), split(y, B, v)
                if l.keys() != r.keys() or any(l[k].bit_count() != r[k].bit_count()
                                               for k in l):
                    return None
                parts = [(l[k], r[k]) for k in sorted(l)]
                new.extend(parts)
                if len(parts) > 1:
                    largest = max(range(len(parts)), key=lambda j: parts[j][0].bit_count())
                    queue.extend(z for j, z in enumerate(parts) if j != largest)
            cells = new
        choices = [(x.bit_count(), i) for i, (x, y) in enumerate(cells)
                   if x.bit_count() > 1]
        if not choices:
            p = [0]*len(A)
            for x, y in cells:
                p[x.bit_length()-1] = y.bit_length()-1
            if all(sum(1 << p[j] for j in bits(row)) == B[p[i]]
                   for i, row in enumerate(A)):
                return p
            return None
        _, i = min(choices)
        x, y = cells[i]
        u = x & -x
        for j in bits(y):
            v = 1 << j
            result = search(cells[:i]+[(u,v),(x^u,y^v)]+cells[i+1:],
                            deque([(u, v)]))
            if result is not None:
                return result
        return None

    return search(initial, deque(initial))

def force_pairs(cells, pairs):
    for i, j in pairs:
        u, v = 1 << i, 1 << j
        k = next(k for k, (x,y) in enumerate(cells) if x & u and y & v)
        x, y = cells[k]
        cells = cells[:k]+[(u,v)]+([(x^u,y^v)] if x != u else [])+cells[k+1:]
    return cells

all276 = (1 << 276) - 1
first23 = (1 << 23) - 1
inc = np.zeros_like(gram, dtype=bool)
inc[:23, 23:] = P.T < 0
inc[23:, :23] = P < 0
A = adjacency(inc)
colors = [(first23, first23), (all276 ^ first23, all276 ^ first23)]
hgens = [shift, affine(2, 0)]
for j in range(3, 23):
    p = transporter(A, A, force_pairs(colors, [(0,0), (1,1), (2,j)]))
    assert p is not None and np.array_equal(gram[np.ix_(p,p)], gram)
    hgens.append(p)
    H = PermutationGroup([Permutation(g) for g in hgens])
    if H.order() == 10200960:
        break
assert H.order() == 10200960

def descendant(i):
    s = np.sign(gram[i])
    labels = [j for j in range(276) if j != i]
    a = (s[:,None] * gram * s[None,:])[np.ix_(labels,labels)] < 0
    return labels, adjacency(a)

src, A = descendant(0)
dst, B = descendant(23)
full = (1 << 275) - 1
q = transporter(A, B, [(full, full)])
assert q is not None
p = [23] + [dst[j] for j in q]
signs = np.sign(gram[0] * gram[p[0],p])
assert np.array_equal(gram[np.ix_(p,p)], signs[:,None]*gram*signs[None,:])
gens = hgens + [p]
G = PermutationGroup([Permutation(g) for g in gens])
assert G.order() == N and G.is_transitive()
print("Verified degree-276 Co3 model: order", G.order(),
      "M23 order", H.order(), "M23 coset index", N//H.order(), flush=True)
with NamedTemporaryFile(prefix="co3-model-", suffix=".npz", dir=Path.cwd(),
                        delete=False) as out:
    np.savez_compressed(out, gram=gram, gens=np.array(gens,dtype=np.uint16),
                        num_m23=len(hgens))
    print("Permutation model artifact:", Path(out.name).name)
```
