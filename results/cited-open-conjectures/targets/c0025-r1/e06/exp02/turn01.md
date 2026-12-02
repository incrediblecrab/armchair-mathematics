```python
from ast import literal_eval
from collections import Counter
from fractions import Fraction as F
from math import factorial, isqrt, lcm, prod
from shutil import which
from subprocess import run

def partitions(n, least=1):
    if n == 0:
        yield ()
    for k in range(least, n + 1):
        for rest in partitions(n - k, k):
            yield (k,) + rest

def splits(t):
    return len(set(t)) == len(t) and all(k % 2 for k in t)

def class_sizes(n):
    sizes = {}
    for t in partitions(n):
        if (n - len(t)) % 2:
            continue
        z = prod(k**a * factorial(a) for k, a in Counter(t).items())
        halves = 2 if splits(t) else 1
        for tag in range(halves):
            sizes[t, tag] = factorial(n) // (z * halves)
    assert sum(sizes.values()) == factorial(n) // 2
    return sizes

def class_key(g):
    seen, cycles = set(), []
    for x in range(len(g)):
        if x not in seen:
            c = []
            while x not in seen:
                seen.add(x)
                c.append(x)
                x = g[x]
            cycles.append(c)
    cycles.sort(key=len)
    t = tuple(map(len, cycles))
    assert (len(g) - len(t)) % 2 == 0
    if not splits(t):
        return t, 0
    # Images of the consecutive letters of the canonical cycles.
    q = [x for c in cycles for x in c]
    return t, sum(x > y for i, x in enumerate(q) for y in q[i+1:]) % 2

classes = {n: class_sizes(n) for n in range(8, 25)}
affine = {
    tuple(v ^ b for v in (0, x, y, x ^ y, z, x ^ z, y ^ z, x ^ y ^ z))
    for x in range(1, 8) for y in range(1, 8) if x != y
    for z in range(1, 8) if z not in (x, y, x ^ y)
    for b in range(8)
}
hits = {class_key(g) for g in affine}
missed = {k: s for k, s in classes[8].items() if k not in hits}
assert len(affine) == 1344
print("A8/AGL3(2): index, missed (type, split tag):size, D, delta")
print(20160 // len(affine), missed, sum(missed.values()), F(sum(missed.values()), 20160))

bounds, order_tables = {}, []
for n, sizes in classes.items():
    primes = [p for p in range(3, n - 2)
              if all(p % d for d in range(2, isqrt(p) + 1))]
    def jordan(t):
        return any(p in t and sum(k % p == 0 for k in t) == 1 for p in primes)
    J = sum(s for (t, tag), s in sizes.items() if jordan(t))
    B = J
    if n == 12:
        # Either H misses (11,1), or it is 2-transitive and misses (3,3,2,2,1,1).
        # In a 2-transitive H, for the support S of a double transposition and
        # X=|S intersect S^h|, E[X(2-X)]=16/12-144/(12*11)>0. Thus X=1
        # occurs; the two double transpositions then have a 3-cycle commutator.
        # An element of the second type cubes to a double transposition.
        alternatives = [(1, 11), (1, 1, 2, 2, 3, 3)]
        assert not any(jordan(t) for t in alternatives)
        B += min(sum(s for (u, tag), s in sizes.items() if u == t)
                 for t in alternatives)
    order = factorial(n) // 2
    bounds[n] = F(B, order)
    print("n, Jordan bound, strengthened bound:", n, F(J, order), bounds[n])
    by_order = Counter()
    for (t, tag), s in sizes.items():
        by_order[lcm(*t)] += s
    order_tables.append([list(pair) for pair in sorted(by_order.items())])

print("Minimum certified bound (mass,n):", min((v, n) for n, v in bounds.items()))
print("Degrees not excluded:", [n for n, v in bounds.items() if v < F(89, 325)])

gap = which("gap")
if gap:
    src = "ordertables := " + repr(order_tables) + ";;\n" + r'''
SizeScreen([4096,24]);;
if LoadPackage("primgrp") = fail then
  Print("NO_PRIMGRP\n");
else
  for deg in [8..24] do
    for idx in [1..NrPrimitiveGroups(deg)] do
      hh := PrimitiveGroup(deg,idx);;
      sz := Size(hh);;
      if sz < Factorial(deg)/2 and ForAll(GeneratorsOfGroup(hh),g->SignPerm(g)=1) then
        loss := Sum(Filtered(ordertables[deg-7],v->sz mod v[1] <> 0),v->v[2]);;
        if 325*loss < 89*Factorial(deg)/2 then
          Print("H ",deg," ",idx," ",sz," ",loss,"\n");
          for cls in ConjugacyClasses(hh) do
            rp := Representative(cls);;
            Print("R ",List([1..deg],j->j^rp),"\n");
          od;
          Print("END_H\n");
        fi;
      fi;
    od;
  od;
  Print("SCAN_DONE\n");
fi;
QUIT;
'''
    result = run([gap, "-q", "-r", "-b"], input=src, text=True,
                 capture_output=True, timeout=220, check=True)
    for line in result.stdout.splitlines():
        if line.startswith("H "):
            n, idx, sz, loss = map(int, line.split()[1:])
            hits = set()
        elif line.startswith("R "):
            hits.add(class_key(tuple(x - 1 for x in literal_eval(line[2:]))))
        elif line == "END_H":
            sizes = classes[n]
            assert hits <= sizes.keys()
            miss = Counter(s for k, s in sizes.items() if k not in hits)
            D = sum(s * m for s, m in miss.items())
            delta = F(D, factorial(n) // 2)
            assert delta >= bounds[n]
            print("GAP survivor (n,id), |H|, order loss, D, delta, missed size:multiplicity:",
                  (n, idx), sz, loss, D, delta, sorted(miss.items()))
    if "SCAN_DONE" not in result.stdout:
        print("GAP library scan incomplete:", result.stderr[-500:], result.stdout[-500:])
else:
    print("No GAP executable; the degree-wise certificates do not require the library.")
```
