```python
from pathlib import Path
from fractions import Fraction
from shutil import which
import gzip, itertools, random, re, subprocess, sys
import numpy as np

G = 4157776806543360000
groups = {"Co1": G, "Co2": 42305421312000, "Co3": 495766656000}
degrees = {"Co2": 98280, "Co3": 8386560}

# Try public software-installation locations not covered by the first run,
# including versioned GAP distributions and an installed but unindexed CTblLib.
prefixes = {Path(sys.prefix), Path("/usr"), Path("/usr/local"),
            Path("/opt"), Path("/opt/homebrew")}
for pattern in ("/opt/gap*", "/opt/GAP*", "/opt/sage*", "/opt/conda",
                "/usr/local/gap*", "/opt/homebrew/Cellar/gap/*"):
    prefixes.update(Path("/").glob(pattern.lstrip("/")))
gaps = [Path(which("gap"))] if which("gap") else []
tables = set()
for p in prefixes:
    gaps.extend(x for x in (p/"gap", p/"bin/gap", p/"local/bin/gap") if x.is_file())
    for sub in ("pkg", "share/gap/pkg", "lib/gap/pkg", "local/share/gap/pkg"):
        root = p/sub
        for lib in root.glob("[Cc][Tt][Bb][Ll][Ll][Ii][Bb]*"):
            tables.update(lib.rglob("cto*.tbl*"))
tables.update(Path.cwd().glob("**/cto*.tbl*"))

gapcode = r'''
if LoadPackage("ctbllib") = fail then QUIT_GAP(1); fi;
t:=CharacterTable("Co1");;
for spec in [["Co2",98280],["Co3",8386560]] do
  h:=CharacterTable(spec[1]);;
  f:=GetFusionMap(h,t);;
  if f=fail or not ForAll(f,IsInt) then Error("no stored fusion"); fi;
  c:=SizesCentralizers(t);; b:=SizesCentralizers(h);;
  pi:=List(c,x->0);;
  for j in [1..Length(f)] do
    pi[f[j]]:=pi[f[j]]+c[f[j]]/b[j];
  od;
  sz:=SizesConjugacyClasses(t);;
  if pi[1]<>spec[2] or pi*sz<>Size(t) or not ForAll(pi,IsInt) then
    Error("invalid induced character");
  fi;
  m:=Difference([1..Length(c)],Set(f));;
  d:=Sum(sz{m});;
  Print(spec[1]," degree=",pi[1]," missed=",ClassNames(t){m},
        " D=",d," delta=",d/Size(t)," comparison=",325*d-89*Size(t),"\n");
od;
Print("FUSIONS_COMPLETE\n");
QUIT;
'''
for gap in dict.fromkeys(gaps):
    p = subprocess.run([str(gap), "-r", "-q", "-b", "-T"], input=gapcode,
                       text=True, capture_output=True, timeout=100)
    print(p.stdout, p.stderr, flush=True)
    if p.returncode == 0 and "FUSIONS_COMPLETE" in p.stdout:
        sys.exit(0)

central, fusion = {}, {}
for path in sorted(tables):
    if path.suffix not in (".gz", ".tbl"):
        continue
    text = (gzip.open(path, "rt", encoding="latin1") if path.suffix == ".gz"
            else path.open(encoding="latin1"))
    with text as reader:
        s = reader.read()
    for name, order in groups.items():
        for match in re.finditer(r"\[\s*"+str(order)+r"\s*,\s*[\d,\s]+\]", s):
            c = list(map(int, re.findall(r"\d+", match.group())))
            if all(x and order % x == 0 for x in c) and sum(order//x for x in c)==order:
                central[name] = c
    for name in degrees:
        rx = r'"'+name+r'"\s*,\s*"Co1"\s*,\s*\[([\d,\s]+)\]'
        for match in re.finditer(rx, s, re.I):
            f = list(map(int, re.findall(r"\d+", match[1])))
            if name in fusion:
                assert fusion[name] == f
            fusion[name] = f
if set(central)==set(groups) and set(fusion)==set(degrees):
    c = central["Co1"]
    for name, degree in degrees.items():
        f, b = fusion[name], central[name]
        assert len(f)==len(b) and all(1<=k<=len(c) for k in f)
        pi = [Fraction() for _ in c]
        for k, z in zip(f,b):
            pi[k-1] += Fraction(c[k-1],z)
        assert pi[0]==degree and all(v.denominator==1 for v in pi)
        assert sum(v*(G//z) for v,z in zip(pi,c))==G
        m = [i+1 for i,v in enumerate(pi) if not v]
        D = sum(G//c[i-1] for i in m)
        print(name, "degree",degree,"missed GAP class indices",m,
              "D",D,"delta",Fraction(D,G),"comparison",325*D-89*G)
    sys.exit(0)
print("Local CTblLib files:",len(tables),"verified raw tables:",sorted(central),
      "stored fusions:",sorted(fusion),flush=True)

# Give the 15 exact class-size witnesses a certificate that does not
# depend on testing any vectors of either norm: det(1-A)det(1+A) != 0.
I = np.eye(24,dtype=np.int32)
E = 8*I
poly = sum(1<<j for j in (0,1,5,6,7,9,11))
code = [0]
for j in range(12):
    r = (poly<<j) | (1<<23)
    code += [x^r for x in code]
signs = np.array([[1-2*((x>>i)&1) for i in range(24)] for x in code],dtype=np.int32)
T = E.copy()
for col in [15]+[x^15 for x in code if x.bit_count()==8 and x&15==15]:
    c = [i for i in range(24) if col>>i&1]
    T[np.ix_(c,c)] -= 4
T[:4] *= -1
cycle = list(range(1,23))+[0,23]
inv = [23]+[(-pow(x,-1,23))%23 for x in range(1,23)]+[0]
perms = [np.arange(24)]
for _ in range(22):
    perms.append(perms[-1][cycle])

witnesses = [(1,35,35),(2,36,36),(11,39,39),(12,26,52),(20,13,156),
             (27,33,33),(35,21,63),(61,28,28),(93,40,40),(112,24,96),
             (131,60,60),(226,42,84),(0,14,168),(69,15,180),(45,30,60)]
assert len({order for _,order,_ in witnesses})==len(witnesses)
D0 = 0
for seed,order,cent in witnesses:
    rng = random.Random(seed)
    a = E.copy()
    for _ in range(16):
        a = a[:,perms[rng.randrange(23)]]
        if rng.randrange(2): a = a[:,inv]
        a = (a*signs[rng.randrange(4096)]@T)//8
    u, projorder, tr = E, None, [24]
    for k in range(1,max(24,order)+1):
        z = u@a
        assert not np.any(z%8)
        u = z//8
        if projorder is None and (np.array_equal(u,E) or np.array_equal(u,-E)):
            projorder = k
        assert int(u.trace())%8==0
        tr.append(int(u.trace())//8)
    assert projorder==order
    coeff = [1]
    for k in range(1,25):
        s = sum(coeff[k-i]*tr[i] for i in range(1,k+1))
        assert s%k==0
        coeff.append(-s//k)
    minus,plus = sum(coeff),sum((-1)**i*v for i,v in enumerate(coeff))
    assert minus%2==plus%2==1 and G%cent==0
    D0 += G//cent
    print("seed/order/centralizer/det(1-A)/det(1+A):",seed,order,cent,minus,plus)
print("Both norms separately: D >=",D0,"delta >=",Fraction(D0,G),
      "325D-89|G| >=",325*D0-89*G)
```
