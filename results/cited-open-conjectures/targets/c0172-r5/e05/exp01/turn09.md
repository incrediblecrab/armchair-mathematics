```python
from collections import Counter, deque
from functools import cache
from itertools import permutations, product

# Avoid choosing five gap lengths or mark patterns. For the control core,
# allow each gap independently to be ANY string of filled V/H sectors,
# including empty. The two mandatory H0s already supply the edge PQ twice.
# Another one-edge H or an empty quadrangle would give >=3 components
# after deleting {P,Q}, impossible in a 2-connected near-triangulation:
# the triangular faces at P link its neighbors minus Q into <=2 paths,
# and every component must meet a neighbor of P.
C = range(4)
sat = [15 if u.bit_count() >= 3 else u for u in range(16)]
tables, numbers = [], {}
def table(rows):
    groups = {}
    for l,r,x,y,p,q in rows:
        mask = sat[x] | (sat[y]<<4) | (sat[p]<<8) | (sat[q]<<12)
        groups.setdefault((l,r),set()).add(mask)
    out = []
    for (l,r),ms in sorted(groups.items()):
        best = []
        for m in sorted(ms,key=lambda m:(-m.bit_count(),m)):
            if not any((m&b)==m for b in best):
                best.append(m)
        out.extend((l,r,m&15,(m>>4)&15,(m>>8)&15,m>>12) for m in sorted(best))
    key = tuple(out)
    if key not in numbers:
        numbers[key]=len(tables)
        tables.append(key)
    return numbers[key]

def unit(d,e):
    rows = []
    for l,r in product(C,repeat=2):
        c=[0,e,l,r]
        N=[{2,3},{2,3},{0,1,3},{0,1,2}]
        for i in (0,1):
            if d & (1<<i):
                if len({c[i],l,r})!=3:
                    break
                for j in (i,2,3):
                    N[j].add(len(c))
                c.append(6-c[i]-l-r)
        else:
            p,q,x,y=(sum(1<<j for j in {c[v] for v in ns}) for ns in N)
            rows.append((l,r,x,y,p,q))
    return table(rows)

@cache
def append(A,B,t):
    by=[[] for _ in C]
    for s,r,z,w,u,v in tables[B]:
        by[s].append((r,z,w,u,v))
    return table((l,r,x,w,p|u,q|v)
                 for l,s,x,y,p,q in tables[A] for r,z,w,u,v in by[s]
                 if (y|z).bit_count()>=t)

relabel=[(f,tuple(sum(1<<f[i] for i in C if (m>>i)&1) for m in range(16)))
         for f in permutations(C)]
@cache
def transposed(A,B):
    rows=[[],[]]
    for e,J in enumerate((A,B)):
        for l,r,x,y,p,q in tables[J]:
            for f,m in relabel:
                if f[l]==0 and f[r] in (0,1):
                    rows[f[r]].append((f[0],f[e],m[p],m[q],m[x],m[y]))
    return tuple(table(z) for z in rows)

units=[tuple(unit(d,e) for e in (0,1)) for d in C]
Q=deque((A,B,1,str(i)) for i,(A,B) in enumerate(units))
seen=set()
fillers={}
while Q:
    A,B,n,w=Q.popleft()
    if (A,B,n) in seen:
        continue
    seen.add((A,B,n))
    fillers.setdefault((False,False,A,B),"V"+w)
    if n==2:
        fillers.setdefault((False,False,*transposed(A,B)),"H"+w)
    for d,(U,V) in enumerate(units):
        Q.append((append(A,U,3),append(B,V,3),2,w+str(d)))

v33=(False,False,*(append(A,A,3) for A in units[3]))
h0=(True,True,*transposed(*units[0]))
def step(state,letter):
    l,r,A,B=state
    s,z,U,V=letter
    t=2 if r and s else 3
    return l,z,append(A,U,t),append(B,V,t)

# BFS on a three-phase automaton retains a shortest witness for each
# signature at each of the three distinguished gaps.
start=(0,v33)
words={start:("V33",)}
Q=deque([start])
transitions=0
while Q:
    phase,state=key=Q.popleft()
    def push(k,a):
        global transitions
        transitions+=1
        if k not in words:
            words[k]=words[key]+(a,)
            Q.append(k)
    for k,a in fillers.items():
        push((phase,step(state,k)),a)
    if phase<2:
        push((phase+1,step(state,h0)),"H0")

def closes(A,t):
    return any(l==r and (x|y).bit_count()>=t and p==q==15
               for l,r,x,y,p,q in tables[A])
out=Counter()
ex={}
for (phase,(l,r,A,B)),w in words.items():
    if phase==2:
        t=2 if l and r else 3
        pair=closes(A,t),closes(B,t)
        out[pair]+=1
        ex.setdefault(pair,w)
        assert any(pair),w
print("Control-core arbitrary-gap automaton: filler generators, transitions:",
      len(fillers),transitions)
print("Reachable states by phase:",sorted(Counter(i for i,_ in words).items()))
print("Final signatures, by (equal,unequal), with shortest examples:")
for pair,k in sorted(out.items()):
    print(pair,k,ex[pair])
```

