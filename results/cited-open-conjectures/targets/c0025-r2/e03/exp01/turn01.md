```python
from fractions import Fraction
from math import gcd, lcm
from random import Random
from shutil import which
import subprocess

degree = 2**24 - 1 - 98_280 - 8_386_560
M = 244_823_040
G = degree * 2**11 * M
assert degree == 8_292_375 and G == 4_157_776_806_543_360_000
print("degree, stabilizer order, group order:", degree, 2**11 * M, G, flush=True)

if which("gap"):
    program = r'''
SizeScreen([240,40]);;
if LoadPackage("ctbllib") <> fail then
  t := CharacterTable("Co1");;
  for id in Maxes(t) do
    h := CharacterTable(id);
    if h <> fail and Size(h)*8292375 = Size(t) then
      Print("frame stabilizer: ", Identifier(h), "\n");
      f := GetFusionMap(h,t);
      if f <> fail then
        s := SizesConjugacyClasses(t);;
        z := Difference([1..Length(s)],Set(f));;
        pc := List([1..Length(s)],i ->
          SizesCentralizers(t)[i] * Sum(Filtered([1..Length(f)],j -> f[j]=i),
              j -> SizesConjugacyClasses(h)[j]) / Size(h));;
        if pc[1] <> 8292375 or Sum([1..Length(s)],i -> s[i]*pc[i]) <> Size(t)
           or not ForAll(pc,IsInt) then Error("coset character check"); fi;
        Print("missed [class,centralizer,size]:\n");
        for i in z do
          Print([ClassNames(t)[i],SizesCentralizers(t)[i],s[i]],"\n");
        od;
        d := Sum(s{z});;
        Print("D=",d," delta=",d/Size(t)," 325D-89|G|=",325*d-89*Size(t),"\n");
        Print("FUSION_CERTIFICATE_COMPLETE\n");
      fi;
    fi;
  od;
fi;
QUIT;
'''
    result = subprocess.run([which("gap"), "-q", "-b", "-T"], input=program,
                            text=True, capture_output=True, timeout=100)
    print(result.stdout, result.stderr, flush=True)
    if "FUSION_CERTIFICATE_COMPLETE" in result.stdout:
        raise SystemExit

# Without stored fusion, compute the rational classes of M24. These are
# the strata for an independent count over the signed frame stabilizer.
from sympy.combinatorics import Permutation, PermutationGroup

I = tuple(range(24))
def mul(s, t):
    return tuple(s[i] for i in t)

def cycles(p):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            c = []
            while i not in seen:
                seen.add(i)
                c.append(i)
                i = p[i]
            out.append(c)
    return sorted(out, key=lambda c: -len(c))

a = tuple((i+1) % 23 for i in range(23)) + (23,)
b = list(I)
for c in [(3,17,10,7,9),(4,13,14,19,5),(8,18,11,12,23),(15,20,22,21,16)]:
    for x, y in zip(c, c[1:]+c[:1]):
        b[x-1] = y-1
b = tuple(b)
j = tuple(23 if x == 0 else 0 if x == 23 else (-pow(x,-1,23)) % 23 for x in I)
gens = [a,b,j]
P = PermutationGroup([Permutation(list(g)) for g in gens])
assert P.order() == M

def permword(p, w):
    return sum(1 << p[i] for i in I if w >> i & 1)

for exps in [(0,1,5,6,7,9,11), (0,2,4,5,6,10,11)]:
    poly = sum(1 << i for i in exps)
    basis = [(poly << k) | (1 << 23) for k in range(12)]
    code = [0]
    for v in basis:
        code += [w ^ v for w in code]
    C = set(code)
    if all(permword(g,v) in C for g in gens for v in basis):
        print("preserved extended Golay polynomial exponents:", exps)
        break
else:
    raise ArithmeticError("generators do not preserve either Golay code convention")

rng = Random(8292375)
walk = I
reps = {(1,)*24: I}
for _ in range(16000):
    walk = mul(rng.choice(gens), walk)
    shape = tuple(map(len, cycles(walk)))
    reps.setdefault(shape, walk)

def rational_class_size(p):
    cs = cycles(p)
    n = lcm(*(len(c) for c in cs))
    if n == 1:
        return 1, M, M
    B = sum(cs, [])
    lengths = {i: len(c) for c in cs for i in c}
    pred = {c[k]: c[k-1] for c in cs for k in range(1,len(c))}
    _, strong = P.schreier_sims_incremental(base=B[:])
    S = [tuple(g(i) for i in I) for g in strong if not g.is_Identity]
    trans = []
    for x in B:
        if not S:
            break
        T = {x:I}
        todo = [x]
        for y in todo:
            for g in S:
                z = g[y]
                if z not in T:
                    T[z] = mul(g,T[y])
                    todo.append(z)
        trans.append(list(T.items()))
        S = [g for g in S if g[x] == x]
    powers = [I]
    for _ in range(1,n):
        powers.append(mul(p,powers[-1]))
    def conjugators(q, k, u):
        if k == len(trans):
            return int(all(u[p[x]] == q[u[x]] for x in I))
        x = B[k]
        forced = q[u[pred[x]]] if x in pred else None
        return sum(conjugators(q,k+1,u if v is I else mul(u,v))
                   for y,v in trans[k]
                   if lengths[u[y]] == lengths[x] and
                   (forced is None or u[y] == forced))
    counts = [conjugators(powers[k],0,I) for k in range(1,n) if gcd(n,k)==1]
    normalizer = sum(counts)
    assert all(c in (0,counts[0]) for c in counts)
    return M * len(counts) // normalizer, counts[0], normalizer

total = 0
for shape,p in sorted(reps.items(), key=lambda item:(lcm(*item[0]),item[0])):
    mass, cent, norm = rational_class_size(p)
    total += mass
    print("M24 stratum:", bytes(p).hex(), "order", lcm(*shape),
          "elements", mass, "centralizer", cent, "cyclic normalizer", norm,
          flush=True)
print("rational-class mass check:", total, "/", M)
assert total == M
```
