```python
from itertools import combinations, permutations
from functools import lru_cache
from collections import defaultdict, Counter
import os, pickle, tempfile

E = list(combinations(range(6), 2))
F = list(combinations(range(4), 2))
ei = {e:i for i,e in enumerate(E)}
fi = {e:i for i,e in enumerate(F)}
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def edgeperm(edges, idx, p):
    return tuple(1 << idx[tuple(sorted((p[i],p[j])))] for i,j in edges)
def image(m, tab):
    return sum(tab[i] for i in bits(m))

@lru_cache(None)
def universe(n):
    return (1 << (1 << n))-1
@lru_cache(None)
def column(n,i):
    d = 1 << i
    return (((1 << d)-1) << d) * (universe(n)//((1 << (2*d))-1))
@lru_cache(None)
def cube(n,yes,no):
    z = universe(n)
    for i in bits(yes):
        z &= column(n,i)
    for i in bits(no):
        z &= ~column(n,i)
    return z

paths = []
for p in permutations(range(6)):
    if p[0] < p[-1]:
        m = sum(1 << ei[tuple(sorted(e))] for e in zip(p,p[1:]))
        paths.append((m,p))
assert len(set(m for m,p in paths)) == 360

# In a sorted six-subset the private vertices come last. Index forbidden
# orders by just those edges which are fixed before the private graph is chosen.
rules = [defaultdict(list) for _ in range(7)]
for q in range(7):
    variable = sum(1<<j for j,(u,v) in enumerate(E) if u >= q)
    for m,p in paths:
        rules[q][m & ~variable].append((m & variable,p))

per4 = [(p,edgeperm(F,fi,p)) for p in permutations(range(4))]
bshapes = [m for m in range(64) if min(image(m,t) for p,t in per4)==m]
assert len(bshapes)==11

def graph(a,b,w):
    g = [0]*12
    def add(i,j):
        g[i] |= 1<<j
        g[j] |= 1<<i
    for i in range(2):
        for j in range(2,6):
            add(i,j)
    if a: add(0,1)
    for h in bits(b):
        i,j=F[h]
        add(i+2,j+2)
    for i in range(6):
        add(i,i+6)
    for h in bits(w):
        i,j=E[h]
        add(i+6,j+6)
    return g

def seeds(a,b):
    g=graph(a,b,0)
    allowed=universe(15)
    obstructions=[]
    for u in combinations(range(12),6):
        q=sum(x<6 for x in u)
        fixed=sum(1<<i for i,(s,t) in enumerate(E) if g[u[s]]>>u[t]&1)
        var={i:1<<ei[u[s]-6,u[t]-6] for i,(s,t) in enumerate(E) if s>=q}
        scope=sum(var.values())
        for local,p in rules[q].get(fixed,()):
            yes=sum(var[h] for h in bits(local))
            no=scope ^ yes
            cut=cube(15,yes,no)
            if allowed & cut:
                obstructions.append((yes,no,tuple(u[i] for i in p)))
                allowed &= ~cut
    return allowed,obstructions

# Forbidden masks of a single new vertex on a five-subset: vertex 5 is
# the new vertex, in *every* possible position of the path, not only at an end.
E5=list(combinations(range(5),2))
bad5=defaultdict(set)
for m,p in paths:
    h=sum(1<<j for j,e in enumerate(E5) if m>>ei[e]&1)
    x=sum(1<<i for i in range(5) if m>>ei[i,5]&1)
    bad5[h].add(x)
sub5=[]
for u in combinations(range(12),5):
    scope=sum(1<<v for v in u)
    sub5.append(([(u[i],1<<u[j]) for i,j in E5],
                 {h:tuple((sum(1<<u[i] for i in bits(x)),scope) for x in xs)
                  for h,xs in bad5.items()}))
def legal_types(g):
    z=universe(12) ^ cube(12,0,63)
    for pairs,tab in sub5:
        h=sum(1<<j for j,(u,b) in enumerate(pairs) if g[u]&b)
        for yes,scope in tab.get(h,()):
            z &= ~cube(12,yes,scope ^ yes)
    return z

small=[sum(1<<i for i in s) for k in range(2,6)
       for s in combinations(range(12),k)]
def biclique(s,g):
    # A spanning non-induced biclique exists iff the complement disconnects.
    reach=s & -s
    todo=reach
    while todo:
        v=(todo & -todo).bit_length()-1
        todo &= todo-1
        new=s & ~reach & ~g[v]
        reach |= new
        todo |= new
    return reach != s

def first_cut(g,z):
    closed=[x | (1<<i) for i,x in enumerate(g)]
    for s in small:
        if s.bit_count()!=3 and not biclique(s,g):
            continue
        cover=0
        for v in bits(s):
            cover |= closed[v]
        if cover==4095 and not (z & cube(12,0,s)):
            return ("empty-T0" if s.bit_count()==3 else "smaller-biclique",s)
    return ("open",0)

rows=[]
seed_paths={}
tot=Counter()
print("Aedge Bmask : labelled-private representatives empty-T0 smaller-biclique open",flush=True)
for a in range(2):
    for b in bshapes:
        valid,obs=seeds(a,b)
        seed_paths[a,b]=obs
        group=[]
        for p,t in per4:
            if image(b,t)==b:
                for sw in (0,1):
                    q=(sw,1-sw)+tuple(i+2 for i in p)
                    group.append(edgeperm(E,ei,q))
        left=set(bits(valid))
        ct=Counter()
        while left:
            w=min(left)
            orb={image(w,t) for t in group}
            assert orb <= left
            left-=orb
            g=graph(a,b,w)
            z=legal_types(g)
            why,s=first_cut(g,z)
            rows.append((a,b,w,len(orb),z,why,s))
            ct[why]+=1
        n=valid.bit_count()
        print(a,b,":",n,sum(ct.values()),ct["empty-T0"],ct["smaller-biclique"],ct["open"],flush=True)
        tot.update(ct)
        tot["fixed-shape-labelled"]+=n
        tot["fully-labelled"]+=n*len({image(b,t) for p,t in per4})
fd,name=tempfile.mkstemp(prefix="biclique24-",suffix=".pickle")
with os.fdopen(fd,"wb") as f:
    pickle.dump((rows,seed_paths),f,protocol=5)
print("totals",dict(tot))
print("replay data",name,"bytes",os.path.getsize(name))
print("seed obstruction (Aedge,Bmask, required/forbidden private-edge masks, induced path):",
      (0,0,seed_paths[0,0][0]))
for why in ("empty-T0","smaller-biclique","open"):
    row=next((r for r in rows if r[5]==why),None)
    if row:
        a,b,w,o,z,_,s=row
        print("example",why,"seed",(a,b,w),"set",tuple(bits(s)),"legal new types",z.bit_count())
```
