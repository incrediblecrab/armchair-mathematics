```python
from itertools import combinations
from functools import cache
from collections import Counter
from hashlib import sha256
from math import factorial
from time import monotonic
from pysat.solvers import Solver

# A bridgeless-targeted face: two fixed 13-cycles, and one free incidence
# per vertex. The joining matching need not run between the cycles:
# enumerate ALL same-side chords as well as arbitrary cross permutations.
# Structural M consists of (1,2),(3,4),...,(11,12) on each cycle.
# Exclude the free pair joining their two local vertices 0.
n = 13
C = [(i,(i+1)%n) for i in range(n)]
P = [e for e in combinations(range(n),2) if e not in {tuple(sorted(x)) for x in C}]
ix = {e:i for i,e in enumerate(P)}
def bits(z):
    while z:
        b=z&-z
        yield b.bit_length()-1
        z^=b

def partial(vs):
    if not vs:
        yield ()
        return
    u,*tail=vs
    yield from partial(tail)
    for k,v in enumerate(tail):
        if (u,v) in ix:
            for q in partial(tail[:k]+tail[k+1:]):
                yield (ix[u,v],)+q

D = [tuple((a+s*i)%n for i in range(n)) for a in range(n) for s in (1,-1)]
EP = [[ix[tuple(sorted((d[u],d[v])))] for u,v in P] for d in D]
allq=set(partial(list(range(n))))
raw=Counter(map(len,allq))
reps=[]; weight=[]
while allq:
    q=allq.pop()
    orb={tuple(sorted(f[j] for j in q)) for f in EP}
    allq.difference_update(orb)
    reps.append(min(orb)); weight.append(len(orb))
order=sorted(range(len(reps)),key=lambda i:(len(reps[i]),reps[i]))
reps=[reps[i] for i in order]; weight=[weight[i] for i in order]
R=len(reps); allr=(1<<R)-1
Qcol=[0]*len(P); Fcol=[0]*n
free=[]
for k,q in enumerate(reps):
    active=set(range(n))
    for j in q:
        Qcol[j]|=1<<k
        active.difference_update(P[j])
    free.append(tuple(sorted(active)))
    for i in active: Fcol[i]|=1<<k
print("13-cycle chord masks by size",sorted(raw.items()),"dihedral representatives",R,flush=True)

def whole(q,U):
    # Each new pivot is first decided as an unrestricted WHOLE graph.
    # Rotate the opposite labeling so its exposed 0 does not mate to 0.
    rot=lambda v:13+(v+1)%13
    base=C+[P[j] for j in q]
    E=base+[(rot(u),rot(v)) for u,v in base]+[(i,rot(i)) for i in U]
    assert len(E)==39 and (0,13) not in E
    I=[set() for _ in range(26)]
    for i,(u,v) in enumerate(E): I[u].add(i); I[v].add(i)
    assert all(len(a)==3 for a in I)
    N=[(I[u]|I[v])-{i} for i,(u,v) in enumerate(E)]
    def x(i,c): return 6*i+c+1
    with Solver(name='g4') as s:
        for i in range(39):
            xs=[x(i,c) for c in range(6)]
            s.add_clause(xs)
            for a,b in combinations(xs,2): s.add_clause([-a,-b])
            for j in N[i].union(*(N[h] for h in N[i])):
                if j<i:
                    for c in range(0 if j in N[i] else 2,6):
                        s.add_clause([-x(i,c),-x(j,c)])
        if not s.solve(): raise RuntimeError(("unrestricted UNSAT; needs proof",E))
        pos=set(s.get_model())
        colors=[next(c for c in range(6) if x(i,c) in pos) for i in range(39)]
        for i,j in combinations(range(39),2):
            if colors[i]==colors[j]:
                assert j not in N[i] and (colors[i]<2 or not (N[i]&N[j]))

# To generalize across ALL cross permutations, try witnesses with matching
# incidences 0, cycle edges 1..5, and a small strong palette at free ports.
# Minimize just this certificate's interface width, NOT an invariant of G.
def x(i,c): return 5*i+c
def cg(j): return 66+j
def fg(i): return 66+len(P)+i
seen_whole=set()
hist=Counter()
width=[None]*R
digest=sha256()
t0=monotonic()
for k in range(1,5):
    with Solver(name='g4') as s:
        for i in range(n):
            xs=[x(i,c) for c in range(1,6)]
            s.add_clause(xs)
            for a,b in combinations(xs,2): s.add_clause([-a,-b])
            for c in range(1,6):
                s.add_clause([-x(i,c),-x((i+1)%n,c)])
                if c>=2: s.add_clause([-x(i,c),-x((i+2)%n,c)])
            for h in ((i-1)%n,i):
                for c in range(2+k,6): s.add_clause([-fg(i),-x(h,c)])
        for j,(u,v) in enumerate(P):
            for a in ((u-1)%n,u):
                for b in ((v-1)%n,v):
                    for c in range(2,6): s.add_clause([-cg(j),-x(a,c),-x(b,c)])
        live=sum(1<<j for j in range(R) if width[j] is None)
        successes=failures=0
        while live:
            j=(live&-live).bit_length()-1
            q,U=reps[j],free[j]
            if j not in seen_whole:
                whole(q,U); seen_whole.add(j)
            hy=[cg(a) for a in q]+[fg(i) for i in U]
            if s.solve(assumptions=hy):
                successes+=1
                pos=set(s.get_model())
                w=[next(c for c in range(1,6) if x(i,c) in pos) for i in range(n)]
                assert all(w[i]!=w[(i+1)%n] and
                           (w[i]==1 or w[i]!=w[(i+2)%n]) for i in range(n))
                S=[set((w[(i-1)%n],w[i]))-{1} for i in range(n)]
                assert all(not(S[P[a][0]]&S[P[a][1]]) for a in q)
                assert all(S[i]<=set(range(2,2+k)) for i in U)
                badq=[a for a,(u,v) in enumerate(P) if S[u]&S[v]]
                badf=[i for i in range(n) if any(c>=2+k for c in S[i])]
                hit=0
                for d,f in zip(D,EP):
                    bad=0
                    for a in badq: bad|=Qcol[f[a]]
                    for i in badf: bad|=Fcol[d[i]]
                    hit|=live&~bad
                for a in bits(hit):
                    width[a]=k
                    hist[len(reps[a]),k]+=weight[a]
                digest.update(bytes((k,*w)))
            else:
                failures+=1
                core=s.get_core()
                assert core is not None and set(core)<=set(hy)
                # Re-solve the returned core before projecting it.
                assert not s.solve(assumptions=core)
                cq=[a for a in q if cg(a) in core]
                cf=[i for i in U if fg(i) in core]
                hit=0
                for d,f in zip(D,EP):
                    h=live
                    for a in cq: h&=Qcol[f[a]]
                    for i in cf: h&=Fcol[d[i]]
                    hit|=h
            assert hit&(1<<j)
            live &= ~hit
    print("port width",k,"witnesses / incompatible cores",successes,failures,
          "unclassified representatives",width.count(None),flush=True)

certified=total=0
for r,count in sorted(raw.items()):
    h=13-2*r
    classes={k:hist[r,k] for k in range(1,5)}
    ok=sum(a*b for k,a in classes.items() for l,b in classes.items() if k+l<=4)
    # Choose the two chord masks, then the bijection on h unpaired ports.
    # Rotation symmetry makes the proportion with the forbidden 0--0 pair
    # h/13^2 in each pair of width classes, including asymmetric masks.
    numerator=factorial(h)*(169-h)
    assert ok*numerator%169==count**2*numerator%169==0
    yes=ok*numerator//169
    alln=count**2*numerator//169
    certified+=yes;total+=alln
    print("chords per side",r,"mask counts by width",classes,
          "certified whole pairings",yes,"not covered",alln-yes)
print("distinct unrestricted pivot graphs tested (one per pivot representative)",
      len(seen_whole),"whole pairings covered",certified,"of",total,
      "word digest",digest.hexdigest(),"seconds",round(monotonic()-t0,2))
```
