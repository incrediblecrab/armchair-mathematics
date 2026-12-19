```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque

# Test disks of unbounded depth: triangulate the heptagon, then repeatedly
# insert a hub into a triangular face and join it to the three corners.
# Each non-rim edge is a private path. Try to prove closure of a finite
# library of exact three-port traces, not just sample a bounded depth.
P = tuple(sum(1 << i for i in t) for t in combinations(range(5), 2))
pairs = tuple(combinations(range(3), 2))
def edge(i,j): return (min(i,j),max(i,j))
def ok(a,b,l):
    return not(a&b) if l==1 else bool(a&b) if l==2 else a!=b if l==3 else True
def eligible(n,E):
    adj=[[] for _ in range(n)]
    for (a,b),l in E.items():
        adj[a].append((b,l)); adj[b].append((a,l))
    for u in range(n):
        d={(u,0):0}
        todo=deque([(u,0)])
        while todo:
            x,p=todo.popleft()
            for y,l in adj[x]:
                z=d[x,p]+l; q=p^(l%2)
                if z>=6 or d.get((y,q),7)<=z: continue
                if y==u and q: return False
                d[y,q]=z; todo.append((y,q))
    return True

pal=[{a:sum(1<<p[j] for j in range(5) if a>>j&1) for a in P}
     for p in permutations(range(5))]
reps=[]; orbit={}
for x in product(P,repeat=3):
    if x not in orbit:
        j=len(reps); reps.append(x)
        for f in pal: orbit[tuple(f[a] for a in x)]=j
assert len(reps)==15
def mask(pred):
    return sum(1<<j for j,t in enumerate(reps) if pred(t))
pairtrace={L:mask(lambda t:all(ok(t[a],t[b],l) for (a,b),l in zip(pairs,L)))
           for L in product((1,2,3),repeat=3)}
startrace={S:mask(lambda t:any(all(ok(x,y,l) for y,l in zip(t,S)) for x in P))
           for S in product((1,2,3,4),repeat=3)}
ALL=(1<<len(reps))-1

# A saturated triangle has a direct 1-, 2- or 3-path on each pair.
# Longer/missing paths can be replaced successively: after deleting them,
# add a 2-path if a 2-walk already exists, otherwise add a 3-path.
# This strengthens coloring constraints and preserves odd girth >=7.
lib={}
for L,base in pairtrace.items():
    E=dict(zip(pairs,L))
    if not eligible(3,E): continue
    choices=[((),base)]
    for S in product((1,2,3),repeat=3):
        trace=base&startrace[S]
        if trace==base: continue
        F=dict(E); F.update({(a,3):l for a,l in enumerate(S)})
        if eligible(4,F): choices.append((S,trace))
    lib[L]=choices
print("Triangle edge profiles:",len(lib),"eligible nonredundant stars per profile:",
      sorted(Counter(len(c)-1 for c in lib.values()).items()),flush=True)

# For each trace calculation quantify the center over ten colors; the
# three child faces are independent conditional on the four corner colors.
K=tuple(combinations(range(4),2))
FACES=((0,1,3),(0,2,3),(1,2,3))
entries=[(j,r+(x,)) for j,r in enumerate(reps) for x in P]
low=sum(1<<(11*j) for j in range(len(reps)))
bits=[1<<(11*j+i%10) for i,(j,t) in enumerate(entries)]
unitmask={(e,l):sum(b for b,(_,t) in zip(bits,entries) if ok(t[e[0]],t[e[1]],l))
          for e in K for l in (1,2,3)}
lift={(f,m):sum(b for b,(_,t) in zip(bits,entries) if
                m>>orbit[tuple(t[a] for a in f)]&1)
      for f in FACES for m in {m for choices in lib.values() for _,m in choices}}
def project(x):
    y=(x+1023*low)&(1024*low)
    return sum((y>>(11*j+10)&1)<<j for j in range(len(reps)))

def shortest_legs(n,E,u):
    U={e for e,l in E.items() if l==1}
    D={e for e,l in E.items() if l==2}
    for a,b in combinations(range(n),2):
        if any(edge(a,z) in U and edge(z,b) in U for z in range(n) if z not in (a,b)):
            D.add((a,b))
    S=[]
    for a in range(3):
        e=(a,u)
        if e in U: S.append(1)
        elif e in D: S.append(2)
        elif E.get(e)==3 or any((edge(a,z) in U and edge(z,u) in D) or
                                 (edge(a,z) in D and edge(z,u) in U)
                                 for z in range(n) if z not in e): S.append(3)
        else: S.append(4)
    return tuple(S)

counts=Counter(); hard=Counter(); examples={}; seen=defaultdict(set)
for ls in product((1,2,3),repeat=6):
    E=dict(zip(K,ls)); outer=tuple(E[e] for e in pairs)
    if not eligible(4,E): continue
    parent=pairtrace[outer]
    x=1023*low
    for e,l in E.items(): x &= unitmask[e,l]
    triangles=[tuple(E[edge(f[i],f[j])] for i,j in pairs) for f in FACES]
    for children in product(*(lib[L] for L in triangles)):
        G=dict(E); n=4; y=x
        for f,(S,m) in zip(FACES,children):
            y &= lift[f,m]
            if S:
                G.update({(a,n):l for a,l in zip(f,S)}); n+=1
        if not eligible(n,G): continue
        t=project(y); seen[outer].add(t)
        if t==parent:
            counts["ports suffice"]+=1; continue
        for u in range(3,n):
            S=shortest_legs(n,G,u)
            if parent&startrace[S]==t:
                # The replacement tree maps edge-by-edge to actual walks
                # inside the old patch, fixes all three ports, and has exactly
                # its full trace. Thus replacement also preserves eligibility
                # in ANY outside context. Length 4 means an omitted leg.
                assert 4 not in S, (S,t)
                assert (S,t) in lib[outer]
                counts["one star suffices"]+=1
                break
        else:
            hard[outer,t]+=1
            examples.setdefault((outer,t),(ls,tuple(S for S,_ in children)))
print("All eligible parent/child compositions:",dict(counts),"unreduced:",sum(hard.values()))
for key,ex in list(examples.items())[:8]: print("Unreduced trace, witness:",key,ex)

# Independently test the final three-port traces on every possible triangle
# among the seven ring vertices. Every eligible choice of private chords is
# redundant on a fixed rim coloring, but a surviving star must also extend.
def act(m,s,r):
    return sum(1<<((s*i+r)%7) for i in range(7) if m>>i&1)
laws=sorted({tuple(sorted(act(m,s,r) for m in law))
             for law in [(5,41,42,82,84),(9,37,42,82,84)]
             for s in (-1,1) for r in range(7)})
colorings=[tuple(sum(1<<j for j,m in enumerate(law) if m>>i&1) for i in range(7))
           for law in laws]
rim={edge(i,(i+1)%7):1 for i in range(7)}
tested=blocked=0
for f in combinations(range(7),3):
    es=[(f[i],f[j]) for i,j in pairs]
    for L,choices in lib.items():
        if any(e in rim and l!=1 for e,l in zip(es,L)): continue
        G=dict(rim); G.update(zip(es,L))
        for S,t in choices:
            graph=dict(G)
            if S: graph.update({(u,7):l for u,l in zip(f,S)})
            if not eligible(8,graph): continue
            for col in colorings:
                tested+=1
                if not(t>>orbit[tuple(col[i] for i in f)]&1): blocked+=1
print("Exact rim-coloring / root triangle / eligible replacement tests:",tested,
      "blocked:",blocked)
print("Closure proves every labeled (5:2) rim coloring extends to all stacked disks:",
      not hard and blocked==0)
```
