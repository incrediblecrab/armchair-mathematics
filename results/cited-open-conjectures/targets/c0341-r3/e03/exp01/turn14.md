```python
from itertools import combinations, permutations, product
from collections import Counter
from functools import lru_cache
from time import monotonic

# Close the library under arbitrary stacking, retaining the actual traces
# that could not be reduced to a star. A trace is a 15-bit set of labeled
# three-port colorings modulo palette permutations, NOT a fractional law.
P = tuple(sum(1 << i for i in t) for t in combinations(range(5), 2))
E3 = tuple(combinations(range(3), 2))
E4 = tuple(combinations(range(4), 2))
faces = ((0,1,3),(0,2,3),(1,2,3))
def ok(a,b,l):
    return not(a&b) if l==1 else bool(a&b) if l==2 else a!=b
pal = [{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in P}
       for p in permutations(range(5))]
reps=[]; orbit={}
for x in product(P,repeat=3):
    if x not in orbit:
        j=len(reps); reps.append(x)
        for f in pal: orbit[tuple(f[a] for a in x)]=j
assert len(reps)==15

def eligible(n,E):
    for t in range(3,n+1):
        for vs in combinations(range(n),t):
            for tail in permutations(vs[1:]):
                if tail[0]>tail[-1]: continue
                w=vs[:1]+tail
                ls=[E.get(tuple(sorted((w[i-1],w[i]))),7) for i in range(t)]
                if sum(ls) in (3,5): return False
    return True

# Short-cycle gluing lemma for saturated triangle separators:
# an excursion of length 2 or 3 between distinct ports can be replaced
# by the direct separator path without increasing length or changing parity.
# Otherwise the child already contains an odd walk of length <=5.
# A length-1 excursion cannot be a new edge: neither a stack nor its
# outside adds parallel direct edges between ports. A length-4 excursion
# in a crossing 5-cycle would have a unit edge as its whole complement;
# that edge is already in the child's boundary, so this is not crossing.
for direct,exc in product((1,2,3),(2,3)):
    if (direct+exc) not in (3,5):
        assert direct<=exc and (direct-exc)%2==0

base={L:sum(1<<j for j,t in enumerate(reps)
            if all(ok(t[a],t[b],l) for (a,b),l in zip(E3,L)))
      for L in product((1,2,3),repeat=3) if eligible(3,dict(zip(E3,L)))}
blocks=[(r+(a,),1<<(11*j+i)) for j,r in enumerate(reps) for i,a in enumerate(P)]
ones=sum(1<<(11*j) for j in range(15))
@lru_cache(None)
def lift(f,mask):
    return sum(b for t,b in blocks if mask>>orbit[tuple(t[i] for i in f)]&1)
@lru_cache(maxsize=50000)
def project(x):
    y=(x+1023*ones)&(1024*ones)
    return sum(((y>>(11*j+10))&1)<<j for j in range(15))

rules=[]
for ls in product((1,2,3),repeat=6):
    E=dict(zip(E4,ls))
    if not eligible(4,E): continue
    L=tuple(E[e] for e in E3)
    children=tuple(tuple(E[f[a],f[b]] for a,b in E3) for f in faces)
    allowed=sum(b for t,b in blocks if all(ok(t[i],t[j],l) for (i,j),l in E.items()))
    rules.append((L,children,allowed,ls))
print("Eligible saturated root triangles / K4 compositions:",len(base),len(rules),flush=True)

known={L:{mask:None} for L,mask in base.items()}
processed=set()
start=monotonic(); complete=False
for level in range(1,100):
    prev={L:tuple(traces) for L,traces in known.items()}
    new=0
    for rid,(L,C,x,ls) in enumerate(rules):
        for ch in product(*(prev[a] for a in C)):
            key=(rid,)+ch
            if key in processed: continue
            processed.add(key)
            t=project(x&lift(faces[0],ch[0])&lift(faces[1],ch[1])&lift(faces[2],ch[2]))
            if t not in known[L]:
                known[L][t]=(ls,tuple(zip(C,ch))); new+=1
        if monotonic()-start>235 or len(processed)>1700000: break
    print("depth / new traces / total / compositions:",level,new,
          sum(map(len,known.values())),len(processed),flush=True)
    if monotonic()-start>235 or len(processed)>1700000: break
    if not new:
        complete=True; break

# Root chords must have the rim distance: every other restrictive length
# would close a 3- or 5-cycle along an arc. Every triangle can occur in
# a triangulated heptagon; the other polygons can be triangulated too.
def dist(a,b): return min((a-b)%7,(b-a)%7)
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
laws=sorted({tuple(sorted(act(m,s,r) for m in law))
             for law in [(5,41,42,82,84),(9,37,42,82,84)]
             for s in (-1,1) for r in range(7)})
cols=[tuple(sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7))
      for law in laws]
@lru_cache(None)
def patch(L,t):
    # Return path lengths using port numbers 0,1,2; new hubs start at 3.
    witness=known[L][t]
    if witness is None: return tuple((*e,l) for e,l in zip(E3,L))
    ls,ch=witness
    E=dict(zip(E4,ls)); nxt=4
    for f,(a,m) in zip(faces,ch):
        part=patch(a,m)
        remap=dict(enumerate(f))
        for u,v,l in part:
            for z in (u,v):
                if z not in remap: remap[z]=nxt; nxt+=1
            key=tuple(sorted((remap[u],remap[v])))
            assert key not in E or E[key]==l
            E[key]=l
    return tuple((*e,l) for e,l in sorted(E.items()))

hist=Counter(); bad=[]
for f in combinations(range(7),3):
    L=tuple(dist(f[a],f[b]) for a,b in E3)
    for t in known[L]:
        mask=sum(1<<j for j,col in enumerate(cols) if t>>orbit[tuple(col[i] for i in f)]&1)
        hist[mask]+=1
        if mask!=16383: bad.append((f,L,t,mask))
print("Closure complete:",complete,"traces per edge profile:",
      sorted(Counter(map(len,known.values())).items()))
print("Root triangle / attainable trace combinations by number of extending laws:",
      sorted(Counter({n:sum(c for m,c in hist.items() if m.bit_count()==n)
                      for n in {m.bit_count() for m in hist}}).items()))
for f,L,t,mask in bad[:5]:
    print("Blocked integral law only: rim ports, extension mask, patch:",f,mask,patch(L,t))
print("All stacked heptagonal disks and all twists eliminated by shared integral laws:",
      complete and not bad)
```
