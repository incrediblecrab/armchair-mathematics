```python
from itertools import product, combinations
from collections import Counter
from time import monotonic

start = monotonic()
D = (1, 2, 3)
P = list(combinations(range(4), 2))
faces = [(0,1,4),(1,2,4),(2,4,5),(2,3,5),(0,3,5),(0,4,5)]
outer = (0, 5)  # representatives (0,1,4) and (0,4,5)
def ok(a,b,c):
    return 2*max(a,b,c) <= a+b+c <= 7
def turn(s):
    d = dict(zip(P,s))
    return tuple(d[tuple(sorted(((a+1)%4,(b+1)%4)))] for a,b in P)

colors = [sum(1<<v for v in x) for x in combinations(range(5),2)]
def triple(a,b,c):
    return (2-(a&b).bit_count(), 2-(a&c).bit_count(),
            2-(b&c).bit_count(), (a&b&c).bit_count())
T = sorted({triple(*x) for x in product(colors,repeat=3)})
ti = {t:i for i,t in enumerate(T)}
def bit(t):
    return 1 << ti[t]
def seamkey(x):
    return tuple(sorted(sum(((a>>h)&1)<<i for i,a in enumerate(x)) for h in range(5)))
reps = {}
for x in product(colors,repeat=4):
    reps.setdefault(seamkey(x),x)
S = list(reps.values())
si = {seamkey(x):i for i,x in enumerate(S)}
rotid = [si[seamkey(x[1:]+x[:1])] for x in S]

allowed,old = {},{}
for d in product(D,repeat=3):
    if not ok(*d):
        continue
    a = sum(bit(t) for t in T if all(h-1<=j<=h for h,j in zip(d,t)))
    allowed[d] = a
    if d==(1,1,1):
        old[d] = (a & ~bit((1,1,1,1)),)
    elif sorted(d)==[1,2,2]:
        old[d] = (a & ~bit((*d,0)), a & ~bit((1,1,1,0)))
    else:
        old[d] = (a,)
assert len(old)==20 and sum(map(len,old.values()))==23

# A 128-bit block per ordered seam orbit. Its 100 low bits are the
# choices of both interior colors, in one fixed seam representative.
raw = [[0]*len(T) for _ in faces]
for i,s in enumerate(S):
    for h,(a,b) in enumerate(product(colors,repeat=2)):
        x = s+(a,b)
        v = 1 << (128*i+h)
        for f,(j,k,l) in enumerate(faces):
            raw[f][ti[triple(x[j],x[k],x[l])]] |= v
N = len(S)
ones = sum(1<<(128*i) for i in range(N))
block = (1<<100)-1
add = ones*block
def project_seam(x):
    hits = ((x+add)>>100)&ones
    return int.from_bytes(hits.to_bytes(16*N,'little')[::16],'little')
def lift_rotated(u):
    return sum(block<<(128*i) for i,j in enumerate(rotid) if (u>>(8*j))&1)

def expand(f,m):
    return sum(r for h,r in enumerate(raw[f]) if (m>>h)&1)
opts = [{d:tuple(expand(f,m) for m in masks) for d,masks in old.items()}
        for f in range(6)]
free = [{d:(expand(f,m),) for d,m in allowed.items()} for f in range(6)]
observable = [{d:[(1<<h,r) for h,r in enumerate(raw[f]) if (m>>h)&1]
               for d,m in allowed.items()} for f in range(6)]
def insert(family,m,w):
    if any((v&m)==v for v in family):
        return
    for v in [v for v in family if (v&m)==m]:
        del family[v]
    family[m]=w

patches = {}
for s in product(D,repeat=6):
    t = dict(zip(P,s))
    if not all(ok(t[a,b],t[a,c],t[b,c]) for a,b,c in combinations(range(4),3)):
        continue
    rows = [r for r in product(D,repeat=4) if all(ok(t[a,b],r[a],r[b]) for a,b in P)]
    seen = {(r[0],r[1],r[2],h[0],h[2],h[3],g) for r,h in product(rows,repeat=2)
            for g in D if all(ok(a,b,g) for a,b in zip(r,h))}
    patches[s] = sorted(seen)
def metrics(s,p):
    a,b,c,d,e,f,g = p
    return ((s[0],a,b),(s[3],b,c),(c,e,g),(s[5],e,f),(s[2],d,f),(a,d,g))

closed,count = {},{}
for s,ps in patches.items():
    mins = {}
    n = 0
    for p in ps:
        ds = metrics(s,p)
        choices = [opt[d] for opt,d in zip(opts,ds)]
        for idx,(a,b,c,d,e,f) in enumerate(product(*choices)):
            m = project_seam(a&b&c&d&e&f)
            insert(mins,m,(p,idx))
            n += 1
    closed[s],count[s] = mins,n
assert sum(count.values())==410154
pairs = sum(n*count[turn(s)] for s,n in count.items())
assert pairs==714286351
print("seam color orbits",N,"closed minimal comparisons",
      sum(len(ms)*len(closed[turn(s)]) for s,ms in closed.items()),
      "preparation seconds",round(monotonic()-start,1),flush=True)

for F in outer:
    mins = {d:{} for d in old}
    tested = bad = open_count = unreduced = 0
    failures = Counter()
    for s,ps in patches.items():
        opposite = [(lift_rotated(u),w) for u,w in closed[turn(s)].items()]
        for p in ps:
            ds = metrics(s,p)
            t = ds[F]
            ob = observable[F][t]
            choices = [opt[d] for opt,d in zip(opts,ds)]
            choices[F] = free[F][t]
            for idx,(a,b,c,d,e,f) in enumerate(product(*choices)):
                x = a&b&c&d&e&f
                open_count += 1
                unreduced += count[turn(s)]
                for u,w in opposite:
                    y = x&u
                    m = sum(h for h,r in ob if y&r)
                    tested += 1
                    if not any((m&v)==v for v in old[t]):
                        bad += 1
                        failures[t] += 1
                    insert(mins[t],m,(s,p,idx,w))
    print("outer",faces[F],"open states",open_count,"full pairs",unreduced,
          "minimal-opposite projections",tested,"containment failures",bad,
          "minimum projection size",min(m.bit_count() for ms in mins.values() for m in ms),
          "distinct minimal projections",sum(map(len,mins.values())),
          "elapsed",round(monotonic()-start,1),flush=True)
    for t,ms in mins.items():
        for m,w in ms.items():
            if not any((m&v)==v for v in old[t]):
                print("NEW",faces[F],t,[T[h] for h in range(len(T)) if (m>>h)&1],
                      "witness (seam,open edges,open option index,(closed edges,closed option index))",w)
```
