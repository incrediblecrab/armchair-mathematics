```python
from pathlib import Path
import tempfile

work = Path(tempfile.mkdtemp(prefix="six9_"))
source = r'''
from collections import Counter

def canon(faces, root=None):
    """Signed edge words, modulo edge relabeling, sphere reflection and rerooting."""
    if root is None:
        counts = Counter(map(len, faces))
        size = min(counts, key=lambda n: (n * counts[n], n))
        roots = [i for i, f in enumerate(faces) if len(f) == size]
    else:
        roots = [root]
    best = None
    for fs in (faces, [f[::-1] for f in faces]):
        owner = {d:i for i,f in enumerate(fs) for d in f}
        word = {d:f[j:]+f[:j] for f in fs for j,d in enumerate(f)}
        for i in roots:
            for start in fs[i]:
                seen = {i}
                names = {}
                queue = [start]
                parts = []
                for head in queue:
                    part = []
                    for d in word[head]:
                        if d not in names:
                            t = len(names)//2 + 1
                            names[d], names[-d] = t, -t
                            h = owner[-d]
                            if h not in seen:
                                seen.add(h)
                                queue.append(-d)
                        part.append(names[d])
                    parts.append(tuple(part))
                key = tuple(parts)
                if best is None or key < best:
                    best = key
    return best

def cubic_children(fs):
    m = sum(map(len,fs))//2
    a,b,c = m+1,m+2,m+3
    for i,f in enumerate(fs):
        other = fs[:i]+fs[i+1:]
        for p,x in enumerate(f):
            for q in range(p,len(f)):
                y = f[q]
                if p == q:
                    twin = {-x:(-b,-a,-x)}
                    left = (a,-c)
                else:
                    twin = {-x:(-a,-x), -y:(-b,-y)}
                    left = (a,)+f[p+1:q]+(y,-c)
                right = (b,)+f[q+1:]+f[:p]+(x,c)
                rest = tuple(tuple(z for d in h for z in twin.get(d,(d,))) for h in other)
                yield rest+(left,right)

def incidence(fs):
    rot = {d:-f[j-1] for f in fs for j,d in enumerate(f)}
    origin = {}
    n = 0
    for start in rot:
        if start not in origin:
            d = start
            while d not in origin:
                origin[d] = n
                d = rot[d]
            assert d == start
            n += 1
    assert n - len(rot)//2 + len(fs) == 2
    assert all(len({origin[d] for d in f}) == len(f) for f in fs)
    return origin,n

def contractions(fs):
    origin,n = incidence(fs)
    masks = [0]*n
    owner = {}
    for i,f in enumerate(fs):
        for d in f:
            masks[origin[d]] |= 1<<i
            owner[d] = i
    for e in range(1,len(owner)//2+1):
        if min(len(fs[owner[e]]),len(fs[owner[-e]])) < 3:
            continue
        if (masks[origin[e]] & masks[origin[-e]]).bit_count() != 2:
            continue
        yield tuple(tuple(d for d in f if abs(d)!=e) for f in fs)

def make():
    # A cubic ear has its tips at two new subdivision points of one face;
    # the two points may be in the same old edge. Start after the first ear.
    cubic = {canon(((1,-2),(2,-3),(3,-1)))}
    for nf in range(4,8):
        cubic = {canon(h) for g in cubic for h in cubic_children(g)}
        print("cubic faces/maps",nf,len(cubic),flush=True)
    rooted = set()
    level = cubic
    while level:
        m = sum(map(len,next(iter(level))))//2
        for g in level:
            for i,f in enumerate(g):
                if len(f)<=4:
                    rooted.add(canon(g,i))
        print("core edges/maps, cumulative rim-marked",m,len(level),len(rooted),flush=True)
        # Any noncubic core is obtained this way: triangulate the simple
        # facial polygons in its dual, then undo the added diagonals.
        level = {canon(h) for g in level for h in contractions(g)}
    return sorted(rooted)
'''
(work/"cores.py").write_text(source)
print("workspace",work,flush=True)
ns = {}
exec(source,ns)
cores = ns["make"]()
import pickle
(work/"cores.pkl").write_bytes(pickle.dumps(cores))
from collections import Counter
print("rim-marked cores by suppressed rim length",sorted(Counter(len(g[0]) for g in cores).items()))
```
