```python
from collections import Counter, deque
from itertools import combinations
from fractions import Fraction
from math import lcm
from shutil import which
from importlib.util import find_spec
from pathlib import Path
import subprocess

print("Offline data tools:", {s: which(s) for s in ("gap", "sage")})
print("Python packages:", {s: find_spec(s) is not None
                           for s in ("libgap", "sage", "mmgroup", "gappy")})
print("Local table files:", [str(p) for pattern in ("**/ctosp*.tbl*", "**/ctomax*.tbl*", "**/ctbllib/PackageInfo.g")
                             for p in Path.cwd().glob(pattern)][:20])
if which("gap"):
    probe = '''
    Print("ctbllib=",LoadPackage("ctbllib")," tomlib=",LoadPackage("tomlib"),"\\n");
    if IsBoundGlobal("CharacterTable") then
      for n in ["M11","M24","J2","Fi24'","B","M"] do
        t:=CharacterTable(n);
        if t<>fail then
          Print(n," classes=",NrConjugacyClasses(t));
          if HasMaxes(t) then Print(" maximal entries=",Length(Maxes(t))); fi;
          Print("\\n");
        fi;
      od;
    fi;
    QUIT;
    '''
    r = subprocess.run([which("gap"), "-q", "-b"], input=probe, text=True,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    print(r.stdout[:3000])

# Compute actual class fusion for subset stabilizers in the natural Mathieu models:
# a G-class meets H precisely when its representative fixes a member of the H-object orbit.
def perm(n, *cycles):
    p = bytearray(range(n))
    for c in cycles:
        for i, j in zip(c, c[1:] + c[:1]):
            p[i-1] = j-1
    return bytes(p)

def inverse(p):
    q = bytearray(len(p))
    for i, j in enumerate(p):
        q[j] = i
    return bytes(q)

def table(p):
    return p + bytes(range(len(p), 256))

def shape(p):
    left = set(range(len(p)))
    out = []
    while left:
        j = next(iter(left))
        k = 0
        while j in left:
            left.remove(j)
            j = p[j]
            k += 1
        out.append(k)
    return tuple(sorted(out))

def subset(p, s):
    image = 0
    while s:
        b = s & -s
        image |= 1 << p[b.bit_length()-1]
        s ^= b
    return image

def run(n, order):
    gens = [perm(n, tuple(range(1,12))), perm(n,(3,7,11,8),(4,10,5,6))]
    if n == 12:
        gens.append(perm(n,(1,12),(2,11),(3,6),(4,8),(5,9),(7,10)))
    tabs = list(map(table, gens))
    identity = bytes(range(n))
    elements = {identity}
    q = deque([identity])
    while q:
        p = q.popleft()
        for t in tabs:
            x = p.translate(t)
            if x not in elements:
                elements.add(x)
                q.append(x)
        assert len(elements) <= order, "Generators exceed the claimed group order"
    assert len(elements) == order
    classes = []
    igens = list(map(inverse, gens))
    while elements:
        rep = min(elements)
        elements.remove(rep)
        q.append(rep)
        size = 0
        while q:
            p = q.popleft()
            size += 1
            tp = table(p)
            for gi, tg in zip(igens, tabs):
                x = gi.translate(tp).translate(tg)
                if x in elements:
                    elements.remove(x)
                    q.append(x)
        classes.append((rep, size, shape(rep)))
    assert sum(x[1] for x in classes) == order
    print(f"\nM{n}, |G|={order}; classes (id,cycle lengths,size):")
    print([(i, c, s) for i, (_,s,c) in enumerate(classes)])
    for k in ([1,2,3,5] if n == 11 else [1,2,3,6]):
        for pairs in ([False,True] if 2*k == n else [False]):
            full = (1 << n)-1
            def canon(s):
                return min(s, full ^ s) if pairs else s
            todo = {canon(sum(1 << i for i in c)) for c in combinations(range(n),k)}
            while todo:
                a = min(todo)
                orb = {a}
                q.append(a)
                while q:
                    s = q.popleft()
                    for g in gens:
                        v = canon(subset(g,s))
                        if v not in orb:
                            orb.add(v)
                            q.append(v)
                todo -= orb
                fixed = [sum(canon(subset(p,s)) == s for s in orb) for p,_,_ in classes]
                assert sum(f*m for f,(_,m,_) in zip(fixed,classes)) == order
                missed = [i for i,f in enumerate(fixed) if not f]
                D = sum(classes[i][1] for i in missed)
                print(f"k={k} complement_pairs={pairs} representative_mask={a:#x}"
                      f" degree={len(orb)} |H|={order//len(orb)} missed={missed}"
                      f" D={D} delta={Fraction(D,order)} 325D-89|G|={325*D-89*order}")
run(11, 7920)
run(12, 95040)
```
