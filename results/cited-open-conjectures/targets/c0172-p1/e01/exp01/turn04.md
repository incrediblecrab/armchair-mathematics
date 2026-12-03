```python
from collections import Counter, deque
from itertools import combinations, product
from pysat.solvers import Minisat22

# A disk with a nonsimple outer boundary can have blocks attached to the
# block containing the hole. Test whether any such attachment can destroy
# an accepted tuple. A hole uses >=4 vertices, so an attached block in a
# frame of order <=12 has at most 12-4+1 = 9 vertices.
def rotation(F):
    rot = {}
    for a,b,c in F:
        for u,v,w in ((a,b,c),(b,c,a),(c,a,b)):
            assert (u,v) not in rot
            rot[u,v] = w
    return rot

def canon(n,F):
    rot = rotation(F)
    rev = {(u,w):v for (u,v),w in rot.items()}
    N = [{v for u,v in rot if u==i} for i in range(n)]
    sig = [(len(row),tuple(sorted(len(N[w]) for w in row))) for row in N]
    freq = Counter(sig)
    root = min(sig,key=lambda s:(freq[s],s))
    best = None
    for v in range(n):
        if sig[v]!=root:
            continue
        low = min(sig[w] for w in N[v])
        for w in N[v]:
            if sig[w]!=low:
                continue
            for turn in (rot,rev):
                queue = [(v,w)]
                label = {v:0}
                rows = []
                for u,first in queue:
                    z = first
                    row = 0
                    while True:
                        if z not in label:
                            label[z] = len(queue)
                            queue.append((z,u))
                        row |= 1<<label[z]
                        z = turn[u,z]
                        if z==first:
                            break
                    rows.append(row)
                key = tuple(rows)
                if best is None or key<best:
                    best = key
    return best

def spheres(n):
    F = [(0,1,2),(0,3,1),(0,2,3),(1,3,2)]
    for v in range(4,n):
        a,b,c = F.pop()
        F.extend([(a,b,v),(b,c,v),(c,a,v)])
    todo = deque([F])
    seen = {canon(n,F)}
    while todo:
        F = todo.popleft()
        yield F
        rot = rotation(F)
        for (u,v),x in rot.items():
            if u>=v:
                continue
            y = rot[v,u]
            if (x,y) in rot:
                continue
            H = [t for t in F if not (u in t and v in t)]
            H += [(x,u,y),(y,v,x)]
            k = canon(n,H)
            if k not in seen:
                seen.add(k)
                todo.append(H)

colors = range(4)
def rooted_blocks(F,n):
    rot = rotation(F)
    for p in range(n):
        N = {v:sorted(w for u,w in rot if u==v and w!=p) for v in range(n) if v!=p}
        lit = lambda v,c: 1+4*v+c
        clauses = []
        for v,row in N.items():
            ls = [lit(v,c) for c in colors]
            clauses.append(ls)
            clauses.extend([-a,-b] for a,b in combinations(ls,2))
            r = min(3,len(row))
            for bad in combinations(colors,r-1):
                clauses.append([lit(w,c) for w in row for c in colors if c not in bad])
        with Minisat22(bootstrap_with=clauses) as s:
            # At degree >=3, a valid whole-block coloring already supplies
            # three colors at the root. Reuse its model for all such roots.
            assert s.solve()
            def witness():
                m = set(s.get_model())
                c = {v:next(i for i in colors if lit(v,i) in m) for v in N}
                assert all(len({c[w] for w in row})>=min(3,len(row)) for row in N.values())
                return c
            base = witness()
            for v,row in N.items():
                if len(row)==2:
                    # After permuting colors, this permits any two distinct
                    # neighbor colors different from the already-fixed root.
                    assert s.solve(assumptions=[lit(v,0),lit(row[0],1),lit(row[1],2)])
                    c = witness()
                    assert c[v] not in {c[w] for w in row}
                else:
                    assert len({base[w] for w in row})>=3
                yield n-1,len(row)

rooted = Counter()
for n,expected in [(4,1),(5,1),(6,2),(7,5),(8,14),(9,50),(10,233)]:
    k = 0
    for F in spheres(n):
        k += 1
        rooted.update(rooted_blocks(F,n))
    assert k==expected
print("rooted block tests by size:",
      {n:sum(k for (s,d),k in rooted.items() if s==n) for n in range(3,10)})
print("rooted tests total",sum(rooted.values()),
      "with two arbitrarily prescribable distinct nonroot colors",
      sum(k for (n,d),k in rooted.items() if d==2))

# Check the only gluing issue numerically: with root color fixed to 0,
# an old valid root must still see min(3,old_degree+added_degree) colors.
# A bridge can contribute any one nonroot color. A degree-two block root
# can contribute any two; a degree-three-or-more root already suffices.
local = 0
for old_degree in range(13):
    for mask in range(16):
        if not min(3,old_degree)<=mask.bit_count()<=old_degree:
            continue
        for added in (1,2):
            assert any((mask|sum(1<<c for c in B)).bit_count()>=min(3,old_degree+added)
                       for B in combinations((1,2,3),added))
            local += 1
print("low-degree gluing cases accepted",local)

# Aggregate the completed one-hole census. Check each row against the
# independent edge-incidence count 2*(s-4)*(3*s-6) per sphere of order s.
rows = [
{15:18},
{10:36,12:36,14:8,15:16},
{10:68,12:68,14:4,15:310},
{7:36,10:210,12:210,14:10,15:1550},
{7:90,10:885,12:885,14:34,15:8606},
{7:530,10:4785,11:42,12:4785,13:42,14:148,15:56772},
{7:2950,10:30101,11:192,12:30101,13:192,14:834,15:407752},
{7:18380,10:210214,11:1222,12:210214,13:1222,14:5688,15:3198660},
{7:126080,10:1569819,11:7412,12:1569819,13:7412,14:37582,15:26124080}]
total = Counter()
marked = 0
for s,k,row in zip(range(5,14),[1,2,5,14,50,233,1249,7595,49566],rows):
    assert sum(row.values())==2*(s-4)*(3*s-6)*k
    total.update(row)
    marked += s*k
print("marked disks",marked,"oriented holes",sum(total.values()),"histogram",sorted(total.items()))
print("no equal-pole tuple",sum(v for m,v in total.items() if not m&3),
      "reject even",sum(v for m,v in total.items() if not m&7),
      "reject odd",sum(v for m,v in total.items() if not m&11))

# Smallest example where equal poles are impossible: wheel on rim 0,1,2,3
# with hub 4, remove 4--0, and take poles 1 and 3. Vertex 2 is the only
# noncorner. Give exact frame-assignment counts, not just SAT status.
q = (1,4,3,0)
for t in [(0,1,0,1),(0,1,0,2),(0,1,2,1),(0,1,2,3)]:
    print("wheel corner tuple",t,"extensions through lone noncorner",
          sum(tuple(c[i] for i in q)==t and len({c[1],c[3],c[4]})==3
              for c in product(colors,repeat=5)))
```
