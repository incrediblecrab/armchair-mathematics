```python
from itertools import product, permutations
from collections import defaultdict, Counter
from functools import lru_cache
import time

# Allow a double fan itself to have children, not just to be a chord-tree
# leaf. Every other edge of its outside face is an independent child slot.
start = time.monotonic()
C = range(4)
B = [1 << i for i in C]
cap = [15 if i.bit_count() >= 3 else i for i in range(16)]
M = [s for s in range(1,16) if cap[s] == s]
P = list(permutations(C))
PM = {p:tuple(sum(B[p[i]] for i in C if s&B[i]) for s in range(16)) for p in P}
@lru_cache(None)
def normalization(c):
    w = tuple(dict.fromkeys(c))
    return tuple(p for p in P if all(p[x]==i for i,x in enumerate(w)))
@lru_cache(None)
def norm(c,m,d):
    ps = normalization(c)
    cc = tuple(ps[0][i] for i in c)
    return frozenset((cc,tuple(PM[p][x] for x in m),d) for p in ps)
def frontier(rs):
    # Discard only rows dominated by another row of the very same object
    # with identical colors and degrees. All future mask tests are monotone.
    g = defaultdict(set)
    for c,m,d in rs:
        g[c,d].add(m)
    out = set()
    for (c,d),ms in g.items():
        keep = []
        for m in sorted(ms,key=lambda m:sum(i.bit_count() for i in m),reverse=True):
            if not any(all((x&y)==x for x,y in zip(m,n)) for n in keep):
                keep.append(m)
                out.add((c,m,d))
    return frozenset(out)

rows = [(a,b,m,n) for a,b in product(C,repeat=2) for m in M if m&B[b]
        for n in M if n&B[a]]
def canonical(r):
    a,b,m,n = r
    return min((p[a],p[b],PM[p][m],PM[p][n]) for p in P)
reps = sorted(set(map(canonical,rows)))
idx = {r:reps.index(canonical(r)) for r in rows}
assert len(reps)==27
def encode(rs):
    return sum(1<<j for j in {idx[a,b,m,n] for (a,b),(m,n),d in rs})
bare = -1
@lru_cache(None)
def child(t,a,b):
    if t==bare: return ((B[b],B[a]),)
    return tuple((m,n) for x,y,m,n in rows if (x,y)==(a,b) and t>>idx[x,y,m,n]&1)

kernels = {}
def submit(desc,states):
    states = tuple(states)
    if not states: raise ValueError(desc)
    k = len(states[0][0])
    for s,sign in product(range(k),(1,-1)):
        order = tuple((s+sign*i)%k for i in range(k))
        rs = set()
        for c,m,d in states:
            cc = tuple(c[i] for i in order)
            mm = tuple(m[i] for i in order)
            dd = tuple(int(0<j<k-1 and d[i]) for j,i in enumerate(order))
            rs.update(norm(cc,mm,dd))
        kernels.setdefault(frontier(rs),desc+(s,sign))
def ms(*xs):
    return cap[sum(B[i] for i in set(xs))]
submit(("triangle",),[(c,(ms(c[1],c[2]),ms(c[0],c[2]),ms(c[0],c[1])),(1,1,1))
                      for c in product(C,repeat=3)])

# p=0, q in {0,1}. An open fan has quadrilateral outside p,f,q,l.
# For the closed fan first take the outside face (p,q,f).
S = frozenset((q,f,g,f,g,ms(f,g)) for q,f,g in product(range(2),C,C))
seen = {}
n = 2
while (min(n,3),S) not in seen:
    seen[min(n,3),S] = n
    op,cl = [],[]
    for q,f,g,u,l,s in S:
        op.append(((0,f,q,l),(s,ms(0,q,g),s,ms(0,q,u)),(n==2,0,n==2,0)))
        if ms(0,q,u)==15:
            cl.append(((0,q,f),(cap[s|B[q]],cap[s|1],ms(0,q,g)),(0,0,0)))
    submit(("open",n),op)
    submit(("closed-pole-face",n),cl)
    S = frozenset((q,f,g,l,v,cap[s|B[v]]) for q,f,g,u,l,s in S for v in C
                  if ms(0,q,u,v)==15)
    n+=1
print("perimeter transfer repeats",n,"from",seen[min(n,3),S],flush=True)

# Other faces of a closed fan: (p,x_i,x_{i+1}). Split the path at that
# edge. On each half, check all vertices except its tip. A missing
# predecessor (-1) means that the tip is also an end of the whole path.
T = frozenset((q,-1,f,B[f]) for q,f in product(range(2),C))
halves = []
while T not in halves:
    halves.append(T)
    T = frozenset((q,l,v,cap[s|B[v]]) for q,u,l,s in T for v in C
                  if cap[1|B[q]|B[v]|(0 if u==-1 else B[u])] == 15)
print("half transfer repeats",len(halves)+1,"from",halves.index(T)+1,flush=True)
for i,A in enumerate(halves,1):
    for j,D in enumerate(halves,1):
        rs = set()
        for q,u,x,s in A:
            for qq,v,y,t in D:
                if qq!=q or cap[s|t|1]!=15: continue  # forgotten pole q sees p
                rs.add(((0,x,y),(cap[s|t|B[q]],cap[1|B[q]|B[y]|(0 if u==-1 else B[u])],
                                  cap[1|B[q]|B[x]|(0 if v==-1 else B[v])]),(0,0,0)))
        submit(("closed-path-face",i,j),rs)
print("oriented undressed core kernels",len(kernels),"by arity,size",
      dict(sorted(Counter((len(next(iter(h))[0]),len(h)) for h in kernels).items())),flush=True)

# Direct enumeration of decorated small fans will be checked against the
# transition below. Select each physical branch table as a whole.
@lru_cache(maxsize=150000)
def augment(first,h,t):
    out = set()
    i,j = (0,1) if first else (1,2)
    for c,m,d in h:
        for x,y in child(t,c[i],c[j]):
            u,v = cap[m[i]|x],cap[m[j]|y]
            if not first and u.bit_count() < (2 if d[i] and t==bare else 3):
                continue
            mm,dd = list(m),list(d)
            mm[i],mm[j] = u,v
            if t!=bare: dd[i]=dd[j]=0
            if first:
                out.add((c,tuple(mm),tuple(dd)))
            else:
                del mm[1],dd[1]
                out.update(norm(c[:1]+c[2:],tuple(mm),tuple(dd)))
    return frontier(out)

def solve_core(h,ts):
    for i,t in enumerate(ts):
        h = augment(i==0,h,t)
    return encode(h)
ear = solve_core(next(h for h,k in kernels.items() if k[0]=="triangle"),(bare,bare))
assert ear!=0
# Independently verify vertices of exact degree two and ternary gluing:
# attach a single ear on each chosen subset of the other three edges.
for n in (2,3,4):
    p,q,f,l=0,1,2,n+1
    cyc = (p,f,q,l)
    for pattern in product((False,True),repeat=3):
        N=[set() for _ in range(2+n+sum(pattern))]
        def edge(a,b):
            N[a].add(b); N[b].add(a)
        for z in range(2,n+2):
            edge(p,z); edge(q,z)
            if z>2: edge(z-1,z)
        k=2+n
        for i,b in enumerate(pattern):
            if b: edge(k,cyc[i]); edge(k,cyc[i+1]); k+=1
        rs=set()
        for tail in product(C, repeat=k-1):
            c=(0,)+tail
            if any(len({c[j] for j in nb})<min(3,len(nb))
                   for a,nb in enumerate(N) if a not in (p,l)): continue
            rs.update(norm((0,c[l]),tuple(ms(*(c[j] for j in N[a])) for a in (p,l)),(0,0)))
        # Reconstruct the kernel directly if its first representative has
        # a different description because two oriented kernels coincided.
        core=set()
        for c in product(C, repeat=n+2):
            if any(ms(c[p],c[q],c[z-1],c[z+1])!=15 for z in range(3,n+1)): continue
            ss=ms(*c[2:])
            core.update(norm(tuple(c[z] for z in cyc),(ss,ms(c[p],c[q],c[3]),ss,
                                                     ms(c[p],c[q],c[n])),(0,0,int(n==2),0)))
        h=frontier(core)
        assert h in kernels
        assert encode(frontier(rs))==solve_core(h,tuple(ear if b else bare for b in pattern)),(n,pattern)
print("24 decorated direct checks passed",flush=True)

# Hash-cons intermediate relations only when they are identical, keeping
# one producing tuple of child IDs. Never OR tables of separate branches.
witness={bare:"edge",ear:"ear"}
diff=sum(1<<j for j,(a,b,m,n) in enumerate(reps) if a!=b)
eq=(1<<27)-1-diff
for it in range(20):
    ts=list(witness)
    for arity in (3,4):
        layer={h:(desc,()) for h,desc in kernels.items() if len(next(iter(h))[0])==arity}
        sizes=[len(layer)]
        for i in range(arity-1):
            following={}
            for h,(desc,word) in layer.items():
                for t in ts:
                    new=augment(i==0,h,t)
                    following.setdefault(new,(desc,word+(t,)))
            layer=following
            sizes.append(len(layer))
        for h,der in layer.items():
            w=encode(h)
            witness.setdefault(w,der)
        print("round",it,"arity",arity,"distinct partial signatures",sizes,flush=True)
    fails=[(hex(t),d) for t,d in witness.items() if t!=bare and not(t&diff)]
    print("frontier-table closure",len(ts),"->",len(witness),"without unequal port",fails[:5],flush=True)
    if len(ts)==len(witness):
        print("FIXED; ordered octahedral outer-face table triples",len(ts)**3,
              "unequal only / either",sum(t!=bare and not(t&eq) for t in ts),
              sum(t==bare or bool(t&eq) for t in ts))
        print("decision tables",','.join('bare' if t==bare else hex(t) for t in sorted(ts)))
        break
    if time.monotonic()-start>200:
        print("incomplete")
        break
```
