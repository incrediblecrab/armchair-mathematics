```python
from itertools import combinations
from collections import Counter
from functools import lru_cache

# Runs 31 and 32: hub with three L arms; hub with three R arms.
# R is a root with two L children. Every core edge, including every
# parent edge, can be independently subdivided and capped.
L = [(u,v) for u in range(3) for v in range(3,6) if (u,v)!=(0,3)]
L += [(0,6),(3,6),(6,7)]  # 7 is the external parent, fixed black
m = len(L)
ep = [(1<<u)|(1<<v) for u,v in L]
U = (1<<(1<<m))-1
zero = [U//((1<<(1<<i))+1) for i in range(m)]
one = [U^a for a in zero]

def indices(a):
    while a:
        b = a & -a
        yield b.bit_length()-1
        a -= b

def fits(mono, hard, budget):
    used = 0 if budget else 1<<7
    for i in indices(mono & hard):
        if used & ep[i]:
            return False
        used |= ep[i]
    owner = {}
    def place(i,seen):
        for v in L[i]:
            if (used>>v)&1 or v in seen:
                continue
            seen.add(v)
            if v not in owner or place(owner[v],seen):
                owner[v] = i
                return True
        return False
    return all(place(i,set()) for i in indices(hard & ~mono))

def local_support(k,budget):
    colors = []
    for black in combinations(range(7),k):
        z = (1<<7) | sum(1<<v for v in black)
        colors.append(sum(1<<i for i,(u,v) in enumerate(L)
                          if not (((z>>u)^(z>>v))&1)))
    todo,yes = U,0
    while todo:
        b = todo & -todo
        f = b.bit_length()-1
        for mono in colors:
            hard = f^mono
            if not fits(mono,hard,budget):
                continue
            for i in range(m):
                h = hard | (1<<i)
                if h!=hard and fits(mono,h,budget):
                    hard = h
            cube = todo
            for i in indices(((1<<m)-1)^hard):
                cube &= one[i] if mono>>i&1 else zero[i]
            assert cube & b
            todo ^= cube
            yes |= cube
            break
        else:
            todo ^= b
    return yes

# Each profile is two bitsets of possible black counts, with respectively
# zero or at most one parent slot available. Tables retain multiplicities
# of labeled decorating masks and one explicit mask per profile.
def record(table,key,count,mask):
    if key in table:
        table[key][0] += count
    else:
        table[key] = [count,mask]

support = [[local_support(k,budget) for k in range(8)] for budget in (0,1)]
leaves = {}
for f in range(1<<m):
    p = tuple(sum(1<<k for k,g in enumerate(row) if g>>f&1) for row in support)
    assert p[0] & ~p[1] == 0
    record(leaves,p,1,f)

@lru_cache(maxsize=131072)
def add(a,b):
    if a.bit_count()>b.bit_count():
        a,b = b,a
    s = 0
    for i in indices(a):
        s |= b<<i
    return s

def pair_table(table,width):
    result = {}
    rows = list(table.items())
    for i,((a,b),(c,f)) in enumerate(rows):
        for j in range(i+1):
            (x,y),(h,g) = rows[j]
            p = (add(a,x),add(a,y)|add(b,x))
            record(result,p,c*h*(1 if i==j else 2),f|(g<<width))
    assert sum(c for c,_ in result.values()) == 1<<(2*width)
    return result

def rev(a,size):
    return sum(1<<(size-i) for i in indices(a))

def make_roots(pairs):
    roots = {}
    for (a,b),(count,f) in pairs.items():
        w0,w1 = rev(a,14),rev(b,14)
        # Black root on raw stem uses both slots; white root uses neither.
        raw = (w1,w1|(a<<1))
        # Black root on subdivided stem uses neither; white root uses one.
        sub = (w0|(b<<1),w1|(b<<1))
        record(roots,raw,count,f<<1)
        record(roots,sub,count,(f<<1)|1)
    assert sum(c for c,_ in roots.values())==1<<23
    return roots

def edges_of_core(mode):
    E = []
    def leaf(start,parent):
        E.extend((start+u, parent if v==7 else start+v) for u,v in L)
    for i in range(3):
        if mode=="L":
            leaf(1+7*i,0)
        else:
            r = 1+15*i
            E.append((0,r))
            leaf(r+1,r)
            leaf(r+8,r)
    return E

def expanded(E,f):
    N = 1+max(max(e) for e in E)
    out = []
    for i,(u,v) in enumerate(E):
        if f>>i&1:
            out.extend([(u,N),(v,N),(N,N+7)])
            out.extend((N+1+a,N+1+b) for a,b in L[:-1])
            N += 8
        else:
            out.append((u,v))
    adj = [set() for _ in range(N)]
    for u,v in out:
        assert u!=v and v not in adj[u]
        adj[u].add(v)
        adj[v].add(u)
    assert all(len(s)==3 for s in adj)
    return N,out

def hub(run,mode,table,pairs,width,arm_size):
    n = 1+3*arm_size
    counts,examples = Counter(),{}
    anchored = Counter()
    for (a,b),(c,f) in pairs.items():
        for (x,y),(h,g) in table.items():
            B = (add(a,y)|add(b,x))<<1  # hub is black
            t = (B>>(n//2-1))&7         # bits for D=-2,0,+2
            tag = (bool(t&2),bool(t&5))
            anchored[t] += c*h
            counts[tag] += c*h
            if tag not in examples:
                examples[tag] = f | (g<<(2*width))
    assert sum(counts.values())==1<<(3*width)
    keys = [(True,False),(False,True),(True,True),(False,False)]
    print("run",run,"n",n,"edges",3*width,"branch profiles",len(table),
          "pair profiles",len(pairs),flush=True)
    print("counts [only zero, only magnitude two, both, neither]",
          [counts[k] for k in keys],"out of",sum(counts.values()),flush=True)
    print("black-hub target masks and counts",sorted(anchored.items()),
          "representative F by (zero,magnitude two)",examples,flush=True)
    if counts[False,False]:
        E,f = edges_of_core(mode),examples[False,False]
        print("SURVIVOR: core, F, expanded (N,E)",E,hex(f),expanded(E,f),flush=True)
    return counts

def lacks_L_and_R(table,n):
    neg,pos = 1<<(n//2),1<<(n//2+1)
    return sum(c for (free,allowed),(c,_) in table.items()
               if not (free&neg or (free&pos and allowed&neg)))

leafpairs = pair_table(leaves,11)
hub(31,"L",leaves,leafpairs,11,7)
roots = make_roots(leafpairs)
print("decorated branch masks containing neither minimal L nor minimal R:",
      "seven-vertex",lacks_L_and_R(leaves,7),
      "fifteen-vertex",lacks_L_and_R(roots,15),flush=True)
rootpairs = pair_table(roots,23)
hub(32,"R",roots,rootpairs,23,15)
```
