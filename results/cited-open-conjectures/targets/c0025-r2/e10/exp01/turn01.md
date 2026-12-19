```python
from fractions import Fraction
from shutil import which
import subprocess

N = 251596800
if which("gap"):
    job = r'''
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("G2(4)");; h := CharacterTable("J2");;
  f := GetFusionMap(h,t);;
  if f <> fail then
    s := SizesConjugacyClasses(t);; b := SizesConjugacyClasses(h);;
    p := List([1..Length(s)], i ->
      SizesCentralizers(t)[i] * Sum(Filtered([1..Length(f)], j -> f[j]=i),
                                              j -> b[j]) / Size(h));;
    if p[1] <> 416 or Sum(s) <> 251596800 or
       s*p <> Size(t) or s*List(p,x->x^2) <> 3*Size(t) then
      Error("coset character checks failed");
    fi;
    z := Filtered([1..Length(p)], i -> p[i]=0);;
    d := Sum(s{z});;
    Print("class, size, fixed points: ",
          List([1..Length(p)],i->[ClassNames(t)[i],s[i],p[i]]),"\n");
    Print("ZERO ",ClassNames(t){z}," D ",d," delta ",d/Size(t),
          " margin ",325*d-89*Size(t)," class sum ",Sum(s),"\n");
    Print("CERTIFIED\n");
  fi;
fi;
QUIT;
'''
    r = subprocess.run([which("gap"), "-q", "-b"], input=job, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=100)
    print(r.stdout, flush=True)
    if "CERTIFIED" in r.stdout:
        raise SystemExit

# Construct the same 416-point action from the G2(4) graph, without ATLAS files.
import random
import base64
import zlib
import numpy as np
from itertools import product
from collections import Counter
from sympy.combinatorics import Permutation, PermutationGroup

def mul(a, b):
    s = 0
    while b:
        if b & 1:
            s ^= a
        b >>= 1
        a <<= 1
        if a & 16:
            a ^= 0x13
    return s

M = [[mul(i,j) for j in range(16)] for i in range(16)]
bar = [mul(mul(x,x),mul(x,x)) for x in range(16)]
def perp(x, y):
    return not (M[x[0]][bar[y[0]]] ^ M[x[1]][bar[y[1]]] ^ M[x[2]][bar[y[2]]])

P = [(1,i,j) for i,j in product(range(16), repeat=2)] + [(0,1,i) for i in range(16)] + [(0,0,1)]
U = [x for x in P if perp(x,x)]
V = [x for x in P if not perp(x,x)]
polar = [sum(1<<i for i,y in enumerate(U) if perp(x,y)) for x in V]
orth = [{j for j,y in enumerate(V) if j>i and perp(x,y)} for i,x in enumerate(V)]
B = [polar[i] | polar[j] | polar[k] for i in range(len(V))
     for j in sorted(orth[i]) for k in sorted(orth[i] & orth[j])]
assert len(U)==65 and len(B)==len(set(B))==416 and all(x.bit_count()==15 for x in B)
A = [sum(1<<j for j,y in enumerate(B) if (x&y).bit_count()==3) for x in B]
assert all(x.bit_count()==100 for x in A)
assert all((A[i]&A[j]).bit_count()==(36 if (A[i]>>j)&1 else 20)
           for i in range(416) for j in range(i))
print("Constructed and checked the (416,100,36,20) graph.", flush=True)

# Individualize one vertex at a time, refining both partitions by adjacency.
rng = random.Random(416)
allpts = (1<<416)-1
def bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b

def match(cells, forced):
    while forced:
        a,b = forced.pop()
        x,y = A[a.bit_length()-1], A[b.bit_length()-1]
        new = []
        for c,d in cells:
            if c & (c-1):
                e,f = c&x,d&y
                if e.bit_count()!=f.bit_count():
                    return None
                if e and e!=c:
                    for m,n in ((e,f),(c^e,d^f)):
                        new.append((m,n))
                        if not (m & (m-1)):
                            forced.append((m,n))
                    continue
            new.append((c,d))
        cells = new
    if len(cells)==416:
        p = [0]*416
        for c,d in cells:
            p[c.bit_length()-1] = d.bit_length()-1
        if all(sum(1<<p[e.bit_length()-1] for e in bits(x))==A[p[i]] for i,x in enumerate(A)):
            return p
        return None
    n,i = min((c.bit_count(),i) for i,(c,d) in enumerate(cells) if c & (c-1))
    c,d = cells[i]
    a = c & -c
    cand = list(bits(d))
    rng.shuffle(cand)
    for b in cand:
        split = [(a,b),(c^a,d^b)]
        ans = match(cells[:i]+split+cells[i+1:], split.copy() if n==2 else [(a,b)])
        if ans is not None:
            return ans
    return None

gens = []
for trial in range(20):
    p = match([(allpts,allpts)], [])
    assert p is not None
    # Aut(graph) = G2(4):2, so every square belongs to the simple subgroup.
    q = Permutation(p)**2
    if q.is_Identity:
        continue
    gens.append(q)
    G = PermutationGroup(gens)
    order = G.order()
    print("square generators",len(gens),"subgroup order",order,flush=True)
    if order==N:
        break
else:
    raise RuntimeError("did not generate G2(4)")
assert G.is_transitive()
print("GENS", [base64.b85encode(zlib.compress(np.array(g.array_form,dtype="<u2").tobytes())).decode()
               for g in gens], flush=True)

H = G.stabilizer(0)
assert H.order()==604800
I = np.arange(416,dtype=np.uint16)
T = [list(t.values()) for t in H.basic_transversals]
tail = I[None,:]
for reps in reversed(T[1:]):
    tail = np.concatenate([np.asarray(g.array_form,dtype=np.uint16)[tail] for g in reps])
freq = Counter()
for g in T[0]:
    f = (np.asarray(g.array_form,dtype=np.uint16)[tail]==I).sum(axis=1)
    freq.update(dict(zip(*[a.tolist() for a in np.unique(f,return_counts=True)])))
assert sum(freq.values())==604800 and 0 not in freq and freq[416]==1
assert all(416*v%k==0 for k,v in freq.items())
hits = {k:416*v//k for k,v in sorted(freq.items())}
D = N - sum(hits.values())
assert sum(k*v for k,v in hits.items())==N
assert sum(k*k*v for k,v in hits.items())==3*N
print("Parent histogram (fixed points : elements)",{0:D,**hits})
print("D",D,"delta",Fraction(D,N),"margin",325*D-89*N,flush=True)
```
