```python
import itertools
from collections import Counter
import networkx as nx
import numpy as np

L = nx.from_graph6_bytes(b"QhfBKWFAWD`B?bA@b?GCFK_Nw??")
ok, emb = nx.check_planarity(L)
assert ok
rimL = list(emb.neighbors_cw_order(4))
L.remove_node(4)
I = nx.Graph()
for i in range(5):
    for f in [(i,(i+1)%5,5+i), (i,5+i,5+(i-1)%5), (10,5+i,5+(i+1)%5)]:
        I.add_edges_from(itertools.combinations(f,2))

# This subprofile is deliberately stronger: every core face is rainbow.
# Thus a witness works for ANY subset of faces stellated once: use the
# missing color at each center, preserving every color already seen.
def proper_orbits(g):
    tri = min(tuple(sorted((u,v,w))) for u,v in g.edges() for w in g[u] if w in g[v])
    c = dict(zip(tri, range(3)))
    order = []
    done = set(c)
    while len(done)<len(g):
        v = max(set(g)-done,key=lambda u:(len(set(g[u])&done),g.degree(u),-u))
        order.append((v, sorted(set(g[v])&done)))
        done.add(v)
    def dfs(i):
        if i==len(order):
            yield dict(c)
            return
        v,ne = order[i]
        used = {c[u] for u in ne}
        for col in range(4):
            if col not in used:
                c[v] = col
                yield from dfs(i+1)
    return list(dfs(0))

def cap(m):
    return 15 if m.bit_count()>=3 else m
perms = list(itertools.permutations(range(4)))
rename = {p:[sum(1<<p[i] for i in range(4) if (m>>i)&1) for m in range(16)] for p in perms}
states = [(x,y,a,b) for x in range(1,4) for y in range(4) if x!=y
          for a,b in itertools.product(range(1,16), repeat=2)
          if cap(a)==a and cap(b)==b and a&1 and a&(1<<y) and b&(1<<x)]
idx = {s:i for i,s in enumerate(states)}
def matches(s,t):
    x,y,a,b=s
    z,w,c,d=t
    return (x,y)==(z,w) and (a|c).bit_count()>=3 and (b|d).bit_count()>=3
def promises(s,t):
    # If already sufficient, the actual set need promise no specific color.
    x,y,a,b=s
    z,w,c,d=t
    return (x,y)==(z,w) and (a==15 or (a&c)==c) and (b==15 or (b&d)==d)
K=np.array([[matches(s,t) for t in states] for s in states],dtype=np.int64)
P=np.array([[promises(s,t) for t in states] for s in states],dtype=np.int64)

alls = {}
for name,g,rim in [('I',I,list(range(5))),('L',L,rimL)]:
    assert all(g.has_edge(rim[i],rim[j]) == ((i-j)%len(rim) in (1,len(rim)-1))
               for i,j in itertools.combinations(range(len(rim)),2))
    cores = proper_orbits(g)
    rows = []
    for c in cores:
        seen = {v:cap(sum(1<<t for t in {c[u] for u in g[v]})) for v in g}
        rows.append((c,seen,{v for v in g if seen[v].bit_count()<min(3,g.degree(v))}))
    print(name,"rim,proper orbits,standalone proper orbits:",
          rim,len(rows),sum(not bad for c,seen,bad in rows),flush=True)
    family=[]
    for i,h in enumerate(rim):
        a,b = rim[i-1],rim[i-2]
        r,t = rim[(i+1)%len(rim)],rim[(i+2)%len(rim)]
        disk = np.zeros_like(K)
        local = np.zeros_like(K)
        for c,seen,bad in rows:
            if bad - {h,a,b,r,t}: continue
            for p in perms:
                if p[c[h]]: continue
                m=rename[p]
                lidx=idx[p[c[a]],p[c[b]],m[seen[a]],m[seen[b]]]
                ridx=idx[p[c[r]],p[c[t]],m[seen[r]],m[seen[t]]]
                disk[lidx,ridx]+=1
                local[lidx,ridx]+=h not in bad
        for flip in range(2):
            D=disk.T if flip else disk
            E=local.T if flip else local
            alls[name,h,flip]=(K@D@P,K@E@P)
        family.append(int(disk.sum()))
    print(name,"pinned private-pass counts by hub:",family,flush=True)

# A specified walk of exact length k in the intersection works at every
# position independently, no matter which sector/hub/reflection is chosen.
# Multiplying the entrywise minima counts independent private completions
# of this ONE walk. No addition over overlapping promise states is used.
def find_walk(W,k,need3):
    nbr=[[(int(v),int(W[u,v])) for v in np.flatnonzero(W[u])] for u in range(len(states))]
    for start in range(len(states)):
        if not nbr[start] or states[start][0]!=1: continue
        paths={(start,1<<1):(1,(start,))}
        for _ in range(k):
            nxt={}
            for (u,m),(prod,path) in paths.items():
                for v,w in nbr[u]:
                    key=(v,m|1<<states[v][0])
                    q=prod*w
                    if q>nxt.get(key,(0,))[0]:
                        nxt[key]=(q,path+(v,))
            paths=nxt
        best=max((p for (u,m),p in paths.items()
                  if u==start and (not need3 or m.bit_count()>=3)),default=None)
        if best: return 4*best[0],tuple(states[j] for j in best[1])
    return None

for names in [('I',),('L',),('I','L')]:
    entries=[A for s,A in alls.items() if s[0] in names]
    for j in (0,1):
        W=np.minimum.reduce([A[j] for A in entries])
        print("families,require locally satisfied hub,common transitions:",names,bool(j),
              np.count_nonzero(W),flush=True)
        for k in (3,4,5,7):
            print("  length, (labeled lower bound, (middle,tip,middle mask,tip mask) walk):",
                  k,find_walk(W,k,not j),flush=True)
```
