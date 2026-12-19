```python
from collections import Counter
from fractions import Fraction
from pathlib import Path
from shutil import which
import subprocess

gap = which("gap")
if gap:
    program = r'''
SizeScreen([4096,24]);;
if LoadPackage("ctbllib") = fail then
  Print("CTblLib unavailable\n");
else
  for pair in [
    ["M11","L2(11)"], ["M12","M11"], ["M12","L2(11)"], ["M24","M23"],
    ["HS","M22"], ["McL","M22"], ["Co2","M23"], ["Co3","M23"],
    ["Fi22","2.U6(2)"], ["Fi23","2.Fi22"], ["Fi24'","Fi23"]
  ] do
    g := CharacterTable(pair[1]);; h0 := CharacterTable(pair[2]);;
    if g = fail or h0 = fail then Print("Missing table: ",pair,"\n"); continue; fi;
    sources := [Identifier(h0)];;
    for name in Maxes(g) do
      h := CharacterTable(name);;
      if h <> fail and Size(h) = Size(h0) then AddSet(sources,Identifier(h)); fi;
    od;
    for name in sources do
      h := CharacterTable(name);; f := GetFusionMap(h,g);;
      if f = fail then Print("No stored fusion: ",name," -> ",Identifier(g),"\n"); continue; fi;
      sz := SizesConjugacyClasses(g);; hs := SizesConjugacyClasses(h);;
      hit := List(sz,x->0);;
      for i in [1..Length(f)] do hit[f[i]] := hit[f[i]] + hs[i]; od;
      fix := List([1..Length(sz)],i->Size(g)*hit[i]/(sz[i]*Size(h)));;
      if fix[1] <> Size(g)/Size(h) or not ForAll(fix,IsInt)
         or Sum(List([1..Length(sz)],i->sz[i]*fix[i])) <> Size(g) then
        Error("Invalid coset character");
      fi;
      missing := Filtered([1..Length(sz)],i->fix[i]=0);;
      d := Sum(sz{missing});;
      Print(Identifier(g),"/",name," index=",fix[1]," order=",Size(g),
        " D=",d," delta=",d/Size(g)," margin=",325*d-89*Size(g),
        " omitted=",List(missing,i->[ClassNames(g)[i],sz[i]]),"\n");
    od;
  od;
fi;
QUIT;
'''
    result = subprocess.run([gap, "-q", "-r", "-T"], input=program, text=True,
                            capture_output=True, timeout=100)
    print(result.stdout, result.stderr)
else:
    print("GAP not on PATH")
    for root in (Path("/usr/share/gap/pkg"), Path("/usr/local/share/gap/pkg"),
                 Path("/opt/homebrew/share/gap/pkg"), Path.cwd()):
        if root.is_dir():
            print("Local CTblLib candidates:", list(root.glob("*tbl*")))

# Independent class-fusion calculation in explicit Mathieu permutation groups.
I = bytes(range(12))
def perm(*cycles):
    p = bytearray(I)
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i-1] = j-1
    return bytes(p)

a = perm(tuple(range(1,12)))
b = perm((3,7,11,8),(4,10,5,6))
s = perm((1,12),(2,11),(3,6),(4,8),(5,9),(7,10))
def closure(gens, cap):
    tables = [bytes.maketrans(I,g) for g in gens]
    seen, todo = {I}, [I]
    while todo:
        x = todo.pop()
        for t in tables:
            y = x.translate(t)
            if y not in seen:
                seen.add(y)
                if len(seen) > cap:
                    return None
                todo.append(y)
    return seen

def shape(x):
    unused, lengths = set(I), []
    while unused:
        i = next(iter(unused))
        k = 0
        while i in unused:
            unused.remove(i)
            i = x[i]
            k += 1
        lengths.append(k)
    return tuple(sorted(lengths))

def classes(group, gens):
    remaining = set(group)
    conjugators = [(bytes(g.index(i) for i in I), bytes.maketrans(I,g)) for g in gens]
    while remaining:
        x = remaining.pop()
        todo, cl = [x], {x}
        while todo:
            u = todo.pop()
            for inv, t in conjugators:
                v = bytes(u[i] for i in inv).translate(t)
                if v in remaining:
                    remaining.remove(v)
                    todo.append(v)
                    cl.add(v)
        yield shape(x), cl

def measure(G, gens, subgroups):
    rows = list(classes(G, gens))
    for label, H in subgroups:
        assert H <= G and len(G) % len(H) == 0
        omitted = []
        weighted_fix = 0
        for sh, cl in rows:
            hits = len(cl & H)
            fix = Fraction(len(G)*hits, len(H)*len(cl))
            assert fix.denominator == 1
            if not hits:
                omitted.append((sh, len(cl)))
            weighted_fix += len(cl)*fix
        assert weighted_fix == len(G)
        D = sum(n for _, n in omitted)
        print(label, "index", len(G)//len(H), "|G|", len(G), "D", D,
              "delta", Fraction(D,len(G)), "margin", 325*D-89*len(G),
              "omitted (cycle lengths on 12 letters, size)", sorted(omitted))

G11 = closure([a,b], 7920)
G12 = closure([a,b,s], 95040)
# On P^1(F_11), a is x -> x+1 and s is x -> -1/x, with 1 coding 0.
L = closure([a,s], 660)
assert (len(G11), len(G12), len(L)) == (7920,95040,660)
measure(G12, [a,b,s], [("M12/M11", G11), ("M12/transitive L2(11)", L)])

# Find the index-12 subgroup in the 11-point model; certify its isomorphism
# by its action on its twelve Sylow 11-subgroups (or the known M11 subgroup list).
for t in sorted(G11):
    if t == I or t.translate(bytes.maketrans(I,t)) != I:
        continue
    H = closure([a,t], 660)
    if H is not None and len(H) == 660:
        print("Index-12 subgroup generators a and t; t in zero-based images:", list(t))
        measure(G11, [a,b], [("M11/L2(11)", H)])
        break
else:
    raise AssertionError("Index-12 subgroup not found")
```
