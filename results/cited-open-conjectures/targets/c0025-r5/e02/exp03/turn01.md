```python
import shutil
import subprocess
from collections import Counter
from math import lcm
from random import Random

gap = shutil.which("gap")
if gap:
    program = r'''
if LoadPackage("ctbllib") = fail then
  Print("NO_CTBL\n");
else
  for p in [["HS","M22",100],["McL","M22",2025],
            ["Co2","M23",4147200],["Co3","M23",48600]] do
    g := CharacterTable(p[1]);; h := CharacterTable(p[2]);;
    if g = fail or h = fail then
      Print("Missing table: ",p,"\n"); continue;
    fi;
    n := Size(g);;
    if n <> p[3]*Size(h) then Error("wrong index"); fi;
    ord := OrdersClassRepresentatives(g);;
    a := Filtered([1..Length(ord)],i->not ord[i] in OrdersClassRepresentatives(h));;
    sz := SizesConjugacyClasses(g);; L := Sum(sz{a});;
    Print(p," absent=",ClassNames(g){a}," L=",L," order margin=",325*L-89*n,"\n");
    f := GetFusionMap(h,g);;
    if f = fail then Print("No stored direct fusion\n"); continue; fi;
    b := Difference([1..Length(ord)],Union(a,Set(f)));;
    S := Sum(sz{b});; D := L+S;;
    Print("shared misses=",ClassNames(g){b}," S=",S," D=",D," delta=",D/n,
          " margin=",325*D-89*n,"\n");
  od;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-b"], input=program, text=True,
                            capture_output=True, timeout=100)
    print(result.stdout, result.stderr, flush=True)
    if result.stdout.count("shared misses=") == 4:
        raise SystemExit

# Construct the two point stabilizers as coordinate groups of the extended
# binary Golay code. This also supplies representatives for a lattice-based
# fixed-point calculation if the character tables are unavailable.
from sympy.combinatorics import Permutation, PermutationGroup

I = tuple(range(24))
def comp(a,b):
    return tuple(a[j] for j in b)

poly = sum(1 << i for i in [0,1,5,6,7,9,11])
C = [0]
for j in range(12):
    C += [w ^ (poly << j) for w in C]
C = [w | ((w.bit_count() % 2) << 23) for w in C]
assert Counter(w.bit_count() for w in C) == {0:1,8:759,12:2576,16:759,24:1}
O = next(w for w in C if w.bit_count()==8 and w >> 23)
J = [i for i in I if not (O >> i)&1]
lab = {i:0 for i in J}
k = 0
for w in C:
    if w & O:
        continue
    trial = {i:x | (((w >> i)&1) << k) for i,x in lab.items()}
    if len(set(trial.values())) == 2**(k+1):
        lab = trial
        k += 1
        if k == 4:
            break
inv = {x:i for i,x in lab.items()}
t = tuple(inv[lab[i]^1] if i in lab else i for i in I)
c = tuple((i+1)%23 if i<23 else i for i in I)
def onword(p,w):
    return sum(1 << p[i] for i in I if w >> i & 1)
assert all(onword(t,w) in setC for setC in [set(C)] for w in C)
M23 = PermutationGroup(Permutation(c),Permutation(t))
M22 = M23.stabilizer(0)
assert (M23.order(),M22.order()) == (10200960,443520)

def cycles(a):
    seen = set()
    out = []
    for i in I:
        if i not in seen:
            row = []
            j = i
            while j not in seen:
                seen.add(j)
                row.append(j)
                j = a[j]
            out.append(tuple(row))
    return out

def chain(H):
    levels = []
    while H.order() > 1:
        p = next(i for i in I if any(g(i)!=i for g in H.generators))
        trans = [tuple(g.array_form) for g in H.orbit_transversal(p)]
        levels.append((p,trans))
        H = H.stabilizer(p)
    return levels

def transport(levels,a,b,count=False):
    # Count t in H with t*a=b*t, or stop at the first witness.
    ca = {i:r[j:]+r[:j] for r in cycles(a) for j,i in enumerate(r)}
    cb = {i:r[j:]+r[:j] for r in cycles(b) for j,i in enumerate(r)}
    def walk(d,t,f,used):
        if d == len(levels):
            return int(all(t[a[i]] == b[t[i]] for i in I))
        p,trans = levels[d]
        total = 0
        for s in trans:
            q = t[s[p]]
            if p in f:
                if q != f[p]:
                    continue
                f1,u1 = f,used
            else:
                r,v = ca[p],cb[q]
                if len(r)!=len(v) or q in used:
                    continue
                f1 = dict(f)
                f1.update(zip(r,v))
                u1 = used.union(v)
            total += walk(d+1,comp(t,s),f1,u1)
            if total and not count:
                return 1
        return total
    return walk(0,I,{},set())

rng = Random(224)
for name,H in [("M22",M22),("M23",M23)]:
    N = int(H.order())
    levels = chain(H)
    reps = {}
    mass = 1
    tries = 0
    while mass < N:
        tries += 1
        h = I
        for p,trans in levels:
            h = comp(h,rng.choice(trans))
        m = lcm(*(len(r) for r in cycles(h)))
        a = I
        for _ in range(1,m):
            a = comp(a,h)
            key = tuple(sorted(map(len,cycles(a))))
            old = reps.setdefault(key,[])
            if any(transport(levels,a,b) for b in old):
                continue
            z = transport(levels,a,a,True)
            assert z and N % z == 0
            old.append(a)
            mass += N//z
            print(name, "size", N//z, "rep",
                  [r for r in cycles(a) if len(r)>1], flush=True)
        assert mass <= N
    print(name,"class equation verified:",mass,"including identity;",
          "ordinary classes",1+sum(map(len,reps.values())),"draws",tries,flush=True)
```
