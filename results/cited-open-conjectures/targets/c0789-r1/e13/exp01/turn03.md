```python
from itertools import combinations
from collections import Counter, defaultdict

V = range(16)
E = list(combinations(V, 2))
idx = {e:i for i,e in enumerate(E)}
def bit(x,y):
    return 1 << idx[min(x,y), max(x,y)]
def bits(m):
    while m:
        u = m & -m
        yield u.bit_length()-1
        m ^= u
G = [(0,) + tuple(1 + 5*((0,2,1)[l] if j%2 else l) + (2**j*i+b)%5
                  for l in range(3) for i in range(5))
     for j in range(4) for b in range(5)]
T = [[bit(g[x],g[y]) for x,y in E] for g in G]
def image(m,t):
    return sum(t[e] for e in bits(m))
def orbit(m):
    return tuple(dict.fromkeys(image(m,t) for t in T))

stars = [sum(bit(v,w) for w in V if w!=v) for v in V]
pencil = tuple(m | (1 << 120) for m in stars)
short = [int(x,16) for x in ('442080001102820210401080420',
                             '442080002090105008801080420')]
old = [orbit(m) for m in short]

# Re-enumerate via h^2 edge orbits. At each vertex choose whole edge
# orbits contributing total degree two; explicitly exclude the others.
neg = G[10]
edgeorbs = sorted({(1<<e) | T[10][e] for e in range(120)})
vertices = sorted((v for v in V if v<=neg[v]),key=lambda v:(v!=neg[v],v))
choices = []
for v in vertices:
    local = [q for q in edgeorbs if q & stars[v]]
    scope = sum(local)
    allowed = []
    for n in (1,2):
        for subset in combinations(local,n):
            take = sum(subset)
            if (take & stars[v]).bit_count()!=2:
                continue
            if v==0 and (take & stars[0]) != bit(0,1)|bit(0,6):
                continue
            allowed.append((take,scope ^ take))
    choices.append(allowed)

# Index choices by what has already been decided, including absent edges.
tables = []
decided = 0
for opts in choices:
    scope = opts[0][0] | opts[0][1]
    overlap = scope & decided
    tab = defaultdict(list)
    for take,drop in opts:
        assert (take | drop)==scope and not (take & drop)
        tab[take & overlap].append(take & ~decided)
    tables.append((overlap,tab))
    decided |= scope
assert decided==(1<<120)-1

def enumerate_masks(i,m):
    if i==len(tables):
        yield m
        return
    overlap,tab = tables[i]
    for add in tab.get(m & overlap,()):
        yield from enumerate_masks(i+1,m | add)

# Use the original four-flag equations, without a gauge or any sign
# symmetry. Track dependencies and check each reported contradiction.
def certificate(rows):
    flags = {(r,p):1 << (1+16*r+j)
             for r,m in enumerate(rows) for j,p in enumerate(bits(m))}
    assert len(flags)==16*len(rows)
    piv = {}
    equations = []
    witnesses = []
    for i,j in combinations(range(len(rows)),2):
        p,q = bits(rows[i] & rows[j])
        eq = 1 ^ flags[i,p] ^ flags[i,q] ^ flags[j,p] ^ flags[j,q]
        dep = 1 << len(equations)
        equations.append(eq)
        while eq>1:
            k = eq.bit_length()
            if k not in piv:
                piv[k] = (eq,dep)
                break
            a,b = piv[k]
            eq ^= a
            dep ^= b
        if eq==1:
            witnesses.append(dep)
    if not witnesses:
        return (len(piv),len(piv),0)
    w = min(witnesses,key=int.bit_count)
    check = 0
    for i in bits(w):
        check ^= equations[i]
    assert check==1
    return (len(piv),len(piv)+1,w.bit_count())

print("short-only (rank, augmented rank, witness length):",
      [certificate(pencil+o) for o in old])
total = 0
cross = [0,0]
passed = [[],[]]
for m in enumerate_masks(0,0):
    total += 1
    compatible = [z for z,o in enumerate(old) if all((m&a).bit_count()==2 for a in o)]
    if not compatible:
        continue
    for z in compatible:
        cross[z] += 1
    orb = orbit(m)
    assert len(orb)==10
    if not all((m&a).bit_count()==2 for a in orb[1:]):
        continue
    for z in compatible:
        rows = pencil+old[z]+orb
        assert all((a&b).bit_count()==2 for a,b in combinations(rows,2))
        passed[z].append((hex(m),certificate(pencil+orb),certificate(rows)))

print("all h^2-invariant seeds at {A0,B0}:",total)
print("passing intersections against the short orbit:",cross)
for z,items in enumerate(passed):
    print("short seed",hex(short[z]),"intersection-compatible extensions",len(items))
    for m,alone,joint in sorted(items):
        print(m,"pencil+10",alone,"pencil+5+10",joint)
```
