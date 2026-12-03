```python
from itertools import product, combinations
from collections import Counter

# Local extension test on the sector disks from run 5, with a stronger
# interface than global SAT: try to decouple all junction choices.
# At sector i normalize a_i=3, a_{i-1}=0, b_i=1. The next junction
# b_{i+1} may be any of 0,1,2. Forbid color 3 on this sector's rim.
# The first internal rim vertex avoids 0, so b_i sees 0,3 and a third
# color, without depending on the opposite sector or the gateway patch.
def initialize(mark):
    return frozenset((1,y,mark,(1<<1)|(1<<y),mark)
                     for y in (1,2) if not mark or y!=1)

def advance(states,mark):
    ans=set()
    for x,y,left,seen,touched in states:
        for z in range(3):
            if mark and y==z: continue
            if not (left or mark) and x==z: continue
            ans.add((y,z,mark,seen|(1<<z),touched|mark))
    return frozenset(ans)

def ends(states):
    return sum(1<<z for z in range(3)
               if any(y==z and (touched or seen==7)
                      for x,y,left,seen,touched in states))

# Cross-check the interface directly on expanded fans. The junction b_0
# is tested using its real additional neighbor of color 0; b_m is the
# next sector's responsibility. The hub and all internal vertices and
# guards are tested against the paper's actual open neighborhoods.
def brute(m,marks):
    ok=0
    for word in product(range(3),repeat=m):
        if word[0]==0: continue
        c=[1,*word,3,0]
        a=m+1; prev=m+2
        A=[set() for _ in c]
        def edge(u,v):
            A[u].add(v); A[v].add(u)
        edge(prev,0); edge(prev,a)
        for j in range(m):
            edge(j,j+1); edge(a,j); edge(a,j+1)
        marked_rainbow=True
        for j,b in enumerate(marks):
            if not b: continue
            t=(a,j,j+1); s={c[v] for v in t}
            if len(s)!=3:
                marked_rainbow=False; break
            g=len(c); c.append(6-sum(s)); A.append(set())
            for v in t: edge(v,g)
        if not marked_rainbow: continue
        if not any(marks) and len({c[j] for j in range(m+1)})!=3: continue
        if all(len({c[w] for w in A[v]})>=min(3,len(A[v]))
               for v in [*range(m),a,*range(prev+1,len(c))]):
            ok|=1<<c[m]
    return ok

for m in range(3,6):
    for w in product((0,1),repeat=m):
        s=initialize(w[0])
        for z in w[1:]: s=advance(s,z)
        assert ends(s)==brute(m,w)

level={initialize(i):str(i) for i in (0,1)}
levels={}; m=1
while frozenset(level) not in levels:
    levels[frozenset(level)]=m
    hist=Counter(ends(s) for s in level)
    fails={mask:min(w for s,w in level.items() if ends(s)==mask)
           for mask in sorted(hist) if mask!=7}
    print("path length",m,"distinct transfers",len(level),
          "endpoint masks",sorted(hist.items()),"short examples",fails,flush=True)
    nxt={}
    for s,word in level.items():
        for mark in (0,1): nxt.setdefault(advance(s,mark),word+str(mark))
    level=nxt;m+=1
print("exact transfer-set repetition: length",m,"equals",levels[frozenset(level)],flush=True)

# A marked gateway octahedron has three prescribed exterior colors
# (vertices 0,1,2). Only interior vertices must be supplied by this
# patch. Verify every guard and every interior vertex after expansion.
outer=(0,1,2)
F=[tuple(j+3 if mask>>j&1 else j for j in range(3)) for mask in range(1,8)]
A=[set() for _ in range(6)]
for t in [outer,*F]:
    for v,w in combinations(t,2): A[v].add(w); A[w].add(v)
hist=Counter(); bad=[]; hardest=[]
for M in range(128):
    count=0
    for w in product(range(4),repeat=3):
        c=[0,1,2,*w]; G=[a.copy() for a in A]
        for j,t in enumerate(F):
            if not (M>>j&1): continue
            s={c[v] for v in t}
            if len(s)!=3: break
            g=len(G); G.append(set(t)); c.append(6-sum(s))
            for v in t: G[v].add(g)
        else:
            if all(len({c[u] for u in G[v]})>=min(3,len(G[v])) for v in range(3,len(G))):
                count+=1
    hist[count]+=1
    if not count: bad.append(M)
    if count==1: hardest.append(M)
print("gateway octahedron normalized extending core counts",sorted(hist.items()),
      "zero masks",bad,"unique-witness masks",hardest,flush=True)
```
