```python
from itertools import combinations, permutations
from functools import reduce
from operator import or_
from collections import Counter

C = tuple(range(6))
A = tuple(range(6,17))
B = tuple(range(17,32))
J, K = C+A, C+B
labels = ["a1","b2","a3","b1","a2","b3"]
labels += [x+y for x,y in combinations("ab12345",2) if x+y not in labels]
name = dict(zip(K,labels))
g = [0]*32
def add(i,j):
    g[i] |= 1<<j
    g[j] |= 1<<i
for i in C:
    add(i,(i+1)%6)
for i,m in zip(A,(42,82,100,73,896,1590,1307,1197,9298,5220,3145)):
    for j in range(i):
        if m>>j & 1:
            add(i,j)
for i,j in combinations(K,2):
    if set(name[i]).isdisjoint(name[j]):
        add(i,j)

# For each five-vertex graph, compute the forbidden neighborhoods of an
# extra vertex by directly walking the resulting labeled six-vertex graph.
p5 = tuple(combinations(range(5),2))
forbidden = {}
for h in range(1024):
    row = [0]*6
    for bit,(i,j) in enumerate(p5):
        if h>>bit & 1:
            row[i] |= 1<<j
            row[j] |= 1<<i
    bad = []
    for m in range(32):
        if h.bit_count()+m.bit_count() != 5:
            continue
        r = [row[i] | ((m>>i & 1)<<5) for i in range(5)] + [m]
        if sorted(t.bit_count() for t in r) != [1,1,2,2,2,2]:
            continue
        seen = 1
        for _ in range(5):
            seen |= reduce(or_,(r[i] for i in range(6) if seen>>i & 1),0)
        if seen == 63:
            bad.append(m)
    forbidden[h] = bad
assert sum(map(len,forbidden.values())) == 360

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length()-1
        m ^= b

def domain(xside,oside):
    # Bit t of D[x] means mask t on oside extends x to this entire seed.
    full = (1 << (1<<len(oside))) - 1
    ones = [full // ((1<<(1<<i))+1) << (1<<i) for i in range(len(oside))]
    assert all(t.bit_count() == (1<<(len(oside)-1)) for t in ones)
    D = {x:full for x in xside}
    for s in combinations(C+oside,5):
        h = sum(((g[s[i]]>>s[j])&1)<<l for l,(i,j) in enumerate(p5))
        if not forbidden[h] or s[-1] in C:
            continue
        nc = sum(v in C for v in s)
        prefixmask = (1<<nc)-1
        fixed = {x:sum(((g[x]>>v)&1)<<i for i,v in enumerate(s[:nc])) for x in xside}
        for m in forbidden[h]:
            matches = [x for x in xside if fixed[x] == m & prefixmask]
            if not matches:
                continue
            block = full
            for i in range(nc,5):
                t = ones[oside.index(s[i])]
                block &= t if m>>i&1 else ~t
            for x in matches:
                D[x] &= ~block
    return D,ones

RD,R1 = domain(A,B)
CD,C1 = domain(B,A)
print("admissible KG extensions, by II vertex:", [RD[i].bit_count() for i in A])
print("admissible II extensions, by KG vertex:", [CD[j].bit_count() for j in B])

T = (17,22,29)
U = (0,5,13)
def covers(t):
    return reduce(or_, (g[i]|1<<i for i in t))
assert set(J) <= set(bits(covers(U))) and set(K) <= set(bits(covers(T)))
allowed = tuple(j for j in B if not (covers(U)>>j & 1))
assert tuple(name[j] for j in T) == ("ab","12","34")
print("possible witnesses against II triple:",[(j,name[j]) for j in allowed])

def consistent(w,z,cols,rows,forced=True):
    # Only use stars at selected rows/columns. Failure of this relaxation is
    # already an obstruction. The witness and forced assignments are fixed
    # even at vertices with no star constraints.
    rd = {i:RD[i] for i in rows}
    cd = {j:CD[j] for j in cols}
    def pin(i,j,v):
        if i in rd:
            t = R1[B.index(j)]
            rd[i] &= t if v else ~t
        if j in cd:
            t = C1[A.index(i)]
            cd[j] &= t if v else ~t
    if forced and w == 6:
        return False
    if forced:
        pin(6,17,1)
    for j in T:
        pin(w,j,0)
    pin(13,z,0)
    while True:
        if not all(rd.values()) or not all(cd.values()):
            return False
        changed = False
        for i in rd:
            for j in cd:
                rbit,cbit = R1[B.index(j)],C1[A.index(i)]
                r,c = rd[i],cd[j]
                if not r&rbit:
                    cd[j] &= ~cbit
                if not r&~rbit:
                    cd[j] &= cbit
                if not c&cbit:
                    rd[i] &= rbit
                if not c&~cbit:
                    rd[i] &= ~rbit
                if not rd[i] or not cd[j]:
                    return False
                changed |= (r != rd[i] or c != cd[j])
        if not changed:
            return True

for force in (False,True):
    for z in allowed:
        small = tuple(sorted(set(T+(z,))))
        print("force",force,"II witness",name[z],
              "KG-witness rows surviving single-star-tests",
              [w for w in A if consistent(w,z,(),A,force) and consistent(w,z,B,(),force)],
              "after propagation on target columns",
              [w for w in A if consistent(w,z,small,A,force)],
              "on all columns",[w for w in A if consistent(w,z,B,A,force)])

# Look for a short certificate: for each witness pair greedily discard
# unnecessary stars in either order. No SAT solver is used for these tests.
for z in allowed:
    groups = {}
    for w in A:
        if consistent(w,z,B,A):
            key = "unresolved"
        else:
            opts = []
            for seq in (A+B,B+A,tuple(reversed(A+B)),tuple(reversed(B+A))):
                keep = set(seq)
                for v in seq:
                    k = keep-{v}
                    if not consistent(w,z,tuple(j for j in B if j in k),tuple(i for i in A if i in k)):
                        keep = k
                opts.append(tuple(sorted(keep)))
            key = min(opts,key=lambda x:(len(x),x))
        groups.setdefault(key,[]).append(w)
    print("II witness",name[z],"sufficient star vertices -> KG witnesses excluded:",groups)
```
