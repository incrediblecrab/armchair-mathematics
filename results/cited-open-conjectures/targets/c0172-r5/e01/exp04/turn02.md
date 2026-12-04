```python
from itertools import permutations, product

# Try to certify whole marking families rather than sample more words.
# Always make H_i=(0,a_i,a_next) and B_i=(a_i,a_next,b_next) rainbow.
# Thus optional H/B insertions can be added AFTER coloring. Check the hub
# even with no insertions. For now take no credit for a marked previous fan.
C = range(4)
S = [(u,t,a,b) for u,t,a,b in product(C, repeat=4)
     if 0 not in (u,a) and u != a and b not in (u,a)]
idx = {s:i for i,s in enumerate(S)}
N = len(S)
third = sum(1<<j for j,s in enumerate(S) if s[2] == 3)
types = [(L,m) for L in (2,3) for m in range(1<<L)]
rels = []
for L,m in types:
    rows = []
    for u,t,a,b in S:
        dest = 0
        for c,d in product(C,repeat=2):
            if c in (0,a) or d in (a,c): continue
            for inside in product(C,repeat=L-1):
                p = (b,)+inside+(d,)
                if any(m>>j&1 and len({a,p[j],p[j+1]}) != 3 for j in range(L)):
                    continue
                if any(not (m & (3<<(j-1))) and len({a,p[j-1],p[j+1]}) != 3
                       for j in range(1,L)):
                    continue
                if not m and len({0,u,c,*p}) < 3: continue
                if not m&1 and len({u,t,a,p[1]}) < 3: continue
                dest |= 1<<idx[a,inside[-1],c,d]
        rows.append(dest)
    rels.append(rows)
print("states, sector types, relation sizes:",N,types,[sum(x.bit_count() for x in r) for r in rels])

# Packed subsets: low half = reachable; high half = reachable along a
# walk that visited inner color 3. All anchors have inner colors 1 and 2.
mask = (1<<N)-1
def make_lookup(rows):
    tabs = []
    for i in range(0,N,8):
        tab = [0]
        for x in rows[i:i+8]:
            tab += [v|x for v in tab]
        tabs.append(tab)
    return tabs
def image(bits,tabs):
    z = 0
    for tab in tabs:
        z |= tab[bits&255]
        bits >>= 8
    return z
def step(x,tabs):
    lo = image(x&mask,tabs)
    hi = image(x>>N,tabs) | (lo&third)
    return lo | (hi<<N)
tables = [make_lookup(r) for r in rels]
common = [mask]*N
for r in rels:
    common = [x&y for x,y in zip(common,r)]
ct = make_lookup(common)
print("edges surviving intersection of all 12 relations:",sum(x.bit_count() for x in common))
for t,b in product(C,(0,3)):
    i = idx[1,t,2,b]
    x = 1<<i
    ns = []
    for n in range(1,21):
        x = step(x,ct)
        if x>>(N+i)&1: ns.append(n)
    print("common-relation return lengths <=20, anchor t,b =",t,b,":",ns)

# Inclusion-minimal images suffice for worst-case words: each next-letter
# operation is monotone. A repeated level certifies all subsequent levels.
for t,b in product(C,(0,3)):
    i = idx[1,t,2,b]
    level = frozenset([1<<i])
    seen = {level:0}
    summaries = []
    for n in range(1,35):
        cand = {step(x,T) for x in level for T in tables}
        minimal = []
        for x in sorted(cand,key=int.bit_count):
            if not any((y&x)==y for y in minimal):
                minimal.append(x)
            if len(minimal)>1500: break
        if len(minimal)>1500:
            print("antichain cap",t,b,n); break
        level = frozenset(minimal)
        summaries.append((n,len(level),all(x>>(N+i)&1 for x in level)))
        if level in seen:
            print("anchor t,b",t,b,"repeated levels",seen[level],n,"(length,width,all-return):",summaries)
            break
        seen[level] = n
    else:
        print("anchor t,b",t,b,"levels:",summaries)
```
