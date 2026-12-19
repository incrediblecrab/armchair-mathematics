```python
from itertools import product
from functools import lru_cache
from time import monotonic

# Three-ring universal closure test. Strengthen bare cells by requiring
# proper horizontal/vertical sides and ignoring their optional diagonals
# when testing neighborhoods. Keep the hub at 0 and stellate its triangles.
cols = [(p,a,b) for p,a,b in product(range(1,4),range(4),range(4))
        if p != a and a != b]
letters = list(product("X><=",repeat=2))  # inner,outer; X is bare
def flag(g):
    return 0 if g[1] != "X" else 1 + (g[0]=="X")
def square(p,a,q,c,g):
    if g=="X": return True
    if g==">": return a!=q
    if g=="<": return p!=c
    return a==q or p==c
def cell(j,k,g):
    p,a,b = cols[j]
    q,c,d = cols[k]
    return (p!=q and a!=c and b!=d and square(p,a,q,c,g[0])
            and square(a,b,c,d,g[1]))

# Remember previous B only if it can matter; previous A only if both
# incoming cells were bare. These are exact states for the strengthened test.
def state(i,j,f):
    return (j,cols[i][2] if f else -1,cols[i][1] if f==2 else -1)
states = [sorted({state(i,j,f) for i in range(27) for j in range(27)
                  if all(x!=y for x,y in zip(cols[i],cols[j]))})
          for f in range(3)]
index = [{s:i for i,s in enumerate(row)} for row in states]
def retire(st,k,f,t):
    j,oldb,olda = st
    p,a,b = cols[j]
    q,c,d = cols[k]
    return ((not(f and t) or len({oldb,d,a})==3) and
            (f!=2 or t!=2 or len({olda,c,p,b})>=3))

lut = {}
for f,g in product(range(3),letters):
    t = flag(g)
    rows = [sum(1<<index[t][state(st[0],k,t)] for k in range(27)
                if cell(st[0],k,g) and retire(st,k,f,t))
            for st in states[f]]
    tabs = []
    for j in range(0,len(rows),8):
        tab = [0]
        for x in rows[j:j+8]:
            tab += [y|x for y in tab]
        tabs.append(tab)
    lut[f,g] = tabs
@lru_cache(maxsize=160000)
def image(s,f,g):
    v = 0
    for byte,tab in zip(s.to_bytes((s.bit_length()+7)//8,"little"),lut[f,g]):
        v |= tab[byte]
    return v

def minimize(values,deadline):
    keep = []
    for i,s in enumerate(sorted(values,key=lambda x:(x.bit_count(),x))):
        if i%100==0 and monotonic()>deadline: raise TimeoutError
        if not any((t&s)==t for t in keep):
            keep.append(s)
    return tuple(sorted(keep))

# With adjacent outer bare cells cut at the first one. Fix this seam's
# ordered rung colors. Unit inner guards of either orientation admit the
# same fixed seam; their flags and all subsequent tests are identical.
def run(inner):
    deadline = monotonic()+78
    g = (inner,"X")
    f = flag(g)
    i = cols.index((1,0,2))
    j = cols.index((2,1,3) if inner=="=" else (2,3,1))
    assert cell(i,j,g)
    if inner==">": assert cell(i,j,("<","X"))
    start = 1<<index[f][state(i,j,f)]
    cap = [sum(1<<h for h,st in enumerate(states[t])
               if st[0]==i and retire(st,j,t,f)) for t in range(3)]
    def step(fam,gs):
        buckets = [set(),set(),set()]
        for t,sets in enumerate(fam):
            for h in gs:
                dest = buckets[flag(h)]
                for s in sets:
                    dest.add(image(s,t,h))
        return tuple(minimize(b,deadline) for b in buckets)
    fam = tuple((start,) if t==f else () for t in range(3))
    fam = step(fam,[h for h in letters if h[1]=="X"])
    seen = {}
    badlengths = []
    try:
        # n is the total circumference, including the fixed seam cell.
        for n in range(2,41):
            if fam in seen:
                print("seam",inner,"exact recurrence",n,"=",seen[fam],
                      "nonclosing lengths before recurrence",badlengths,flush=True)
                return
            seen[fam]=n
            bad = [sum(not (s&cap[t]) for s in sets) for t,sets in enumerate(fam)]
            if any(bad): badlengths.append(n)
            print("seam",inner,"n",n,"minima",tuple(map(len,fam)),
                  "nonclosing",bad,flush=True)
            fam = step(fam,letters)
    except TimeoutError:
        print("seam",inner,"frontier time cutoff",flush=True)

print("state counts",list(map(len,states)),flush=True)
for inner in (">","=","X"):
    run(inner)
```
