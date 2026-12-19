```python
from itertools import combinations
from time import monotonic
from pysat.solvers import Solver

# One period: two columns of height two, plus a third square atop the even column.
# Grid IDs are 3*x+y for y<=2; the two tooth tips are 9,10 from left to right.
# Hubs 11..15: even lower, even upper, odd lower, odd upper, tooth.
# Within each square the four face bits are bottom, right, top, left.
squares = [(0,0), (0,1), (1,0), (1,1), (0,2)]
def grid(x,y):
    return 3*x+y if y<=2 else 9+x

adj = [[set() for v in range(16)] for p in range(2)]
faces = []
for k,(x,y) in enumerate(squares):
    q = [grid(x,y),grid(x+1,y),grid(x+1,y+1),grid(x,y+1)]
    for i in range(4):
        t = (q[i],q[(i+1)%4],11+k)
        faces.append(t)
        for a,b in combinations(t,2):
            adj[x][a].add(b)
            adj[x][b].add(a)

s = Solver(name='g4')
nv = 0
def var():
    global nv
    nv += 1
    return nv
def either(xs):
    z = var()
    s.add_clause([-z]+xs)
    for a in xs:
        s.add_clause([-a,z])
    return z

col = [[var() for c in range(4)] for v in range(16)]
for row in col:
    s.add_clause(row)
    for a,b in combinations(row,2):
        s.add_clause([-a,-b])
s.add_clause([col[0][0]])

# An interval [lo,hi] asks for one base coloring valid for every mask in it.
# Faces of hi must be rainbow. Only insertions in lo can be relied upon.
H = [var() for _ in faces]
L = [var() for _ in faces]
extra = [[[[ ] for c in range(4)] for v in range(16)] for p in range(2)]
for j,t in enumerate(faces):
    p = squares[j//4][0]
    s.add_clause([-L[j],H[j]])
    for c in range(4):
        for a,b in combinations(t,2):
            s.add_clause([-H[j],-col[a][c],-col[b][c]])
        # Eliminate the insertion by giving it the missing corner color.
        m = var()
        s.add_clause([-m,L[j]])
        for v in t:
            s.add_clause([-m,-col[v][c]])
        s.add_clause([m,-L[j]]+[col[v][c] for v in t])
        for v in t:
            extra[p][v][c].append(m)

incoming = {}
for p in range(2):
    outgoing = {}
    for v in range(16):
        if not adj[p][v]:
            continue
        seen = [either([col[w][c] for w in sorted(adj[p][v])] + extra[p][v][c]
                      + ([incoming[v][c]] if v in incoming else []))
                for c in range(4)]
        if p==0 and v in (3,4,5):
            outgoing[v] = seen
        else:
            assert len(adj[0][v] | adj[1][v]) >= 3
            for a,b in combinations(seen,2):
                s.add_clause([a,b])  # at most one of the four colors missing
    incoming = outgoing
assert not incoming

# A stronger positive certificate: the standalone period passes BOTH end checks,
# and the two boundary triples have the same equality pattern. Then copies can
# be glued, renaming colors, for EVERY positive number of periods.
close = var()
for i,j in combinations(range(3),2):
    for a in range(4):
        for b in range(4):
            for l,r in [(0,6),(6,0)]:
                s.add_clause([-close,-col[l+i][a],-col[l+j][a],-col[r+i][b],col[r+j][b]])

def assumptions(lo,hi):
    return [H[i] for i in range(20) if hi>>i&1]+[-L[i] for i in range(20) if not lo>>i&1]

def verify(w,lo,hi):
    nbr = [set(w[u] for u in adj[0][v] | adj[1][v]) for v in range(16)]
    for j,t in enumerate(faces):
        cs = {w[v] for v in t}
        if hi>>j&1:
            assert len(cs)==3
        if lo>>j&1:
            missing, = set(range(4))-cs
            for v in t:
                nbr[v].add(missing)
    assert all(len(q)>=3 for q in nbr)
    assert all((w[i]==w[j])==(w[6+i]==w[6+j]) for i,j in combinations(range(3),2))

start = monotonic()
for tooth in [1,0]+list(range(2,16)):
    stack = [(tooth<<16,(tooth<<16)|65535)]
    covered = calls = leaves = 0
    examples = []
    while stack and monotonic()-start < 235:
        lo,hi = stack.pop()
        asm = assumptions(lo,hi)
        calls += 1
        if s.solve(assumptions=[close]+asm):
            model = set(s.get_model())
            w = tuple(next(c for c in range(4) if row[c] in model) for row in col)
            verify(w,lo,hi)
            leaves += 1
            covered += 1<<(hi^lo).bit_count()
            if len(examples)<4:
                examples.append((f'{lo:05x}',f'{hi:05x}',''.join(map(str,w))))
        elif lo==hi:
            unrestricted = s.solve(assumptions=[-close]+asm)
            print('first mask with no repeatable standalone tile:',f'{lo:05x}',
                  'unrestricted one-period scalar:',int(unrestricted),flush=True)
            break
        else:
            core = set(s.get_core())
            free = [i for i in range(20) if (hi^lo)>>i&1]
            i = max(free,key=lambda k: int(H[k] in core)+int(-L[k] in core))
            bit = 1<<i
            stack.extend([(lo|bit,hi),(lo,hi^bit)])
    print(f'tooth={tooth:x} covered={covered}/65536 leaves={leaves} calls={calls}',
          'interval witnesses:',examples,flush=True)
    if monotonic()-start>=235:
        break
```
