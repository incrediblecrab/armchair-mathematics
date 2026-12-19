```python
from itertools import combinations
from collections import Counter
from fractions import Fraction
from math import lcm
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver

# Strip the 41-vertex maximizer down to the seed and the five paths
# carrying its dual weight. Check the lower bound without using an LP.
n = 12
seed = [(0,0,3,1), (0,0,6,3), (1,3,9,3)]
extra = [(0,0,7,3), (1,2,9,3), (1,2,10,3), (1,3,8,2), (0,7,11,3)]
rim_support = {0,2,3,7,8,9,10,11}
def cross(a,b,c,d):
    return a<c<b<d or c<a<d<b
assert all(s!=t or not cross(a,b,c,d)
           for (s,a,b,L),(t,c,d,K) in combinations(seed+extra,2))
G = [set() for _ in range(n)]
def link(a,b):
    G[a].add(b); G[b].add(a)
for a in range(n):
    link(a,(a+1)%n)
support = set(rim_support)
for e in seed+extra:
    _,a,b,L = e
    u = a
    for _ in range(1,L):
        v = len(G)
        G.append(set())
        link(u,v)
        if e in extra: support.add(v)
        u = v
    link(u,b)
def odd_girth():
    from collections import deque
    best = 100
    for a in range(len(G)):
        q = deque([(a,0)])
        dist = {(a,0):0}
        while q:
            u,p = q.popleft()
            if (u,p)==(a,1):
                best=min(best,dist[u,p]); break
            for v in G[u]:
                k=v,1-p
                if k not in dist:
                    dist[k]=dist[u,p]+1; q.append(k)
    return best
S = sorted(support)
nb = [sum(1<<j for j,v in enumerate(S) if v in G[u]) for u in S]
def indpoly(avail):
    if not avail: return Counter({0:1})
    bit=avail&-avail; i=bit.bit_length()-1
    x=indpoly(avail^bit)
    for k,v in indpoly((avail^bit)&~nb[i]).items(): x[k+1]+=v
    return x
hist=indpoly((1<<len(S))-1)
og=odd_girth()
assert len(G)==25 and len(S)==17 and max(hist)==7 and og==7
print("reduced extremizer: n, odd girth, W, A:",len(G),og,len(S),max(hist),
      "support independence polynomial",sorted(hist.items()),flush=True)

# Try to replace the mixed-denominator family cover with a single
# circular target. An interval assignment is an exact, integral law.
P=[]; pages=[]
for a,b in combinations(range(n),2):
    if b-a in (1,11): continue
    sides=[s for s in (0,1) if all(s!=t or not cross(a,b,c,d)
                                  for t,c,d,L in seed)]
    for L in (1,2,3):
        if sides and not any((a,b,L)==(c,d,K) for _,c,d,K in seed):
            P.append((a,b,L)); pages.append(sides)
adj=[[] for _ in range(n)]
def edge(a,b,L,i):
    adj[a].append((b,L,i)); adj[b].append((a,L,i))
for a in range(n): edge(a,(a+1)%n,1,-1)
for _,a,b,L in seed: edge(a,b,L,-1)
for i,(a,b,L) in enumerate(P): edge(a,b,L,i)
conf=set()
def walk(r,u,seen,t,ids):
    for v,L,i in adj[u]:
        z=t+L
        if v==r and ids and z in (3,5):
            conf.add(frozenset(j for j in (*ids,i) if j>=0))
        elif z<=4 and v>r and not seen>>v&1:
            walk(r,v,seen|1<<v,z,(*ids,i))
for r in range(n): walk(r,r,1<<r,0,())
assert frozenset() not in conf
live=[i for i in range(len(P)) if frozenset([i]) not in conf]
pairs={tuple(sorted(c)) for c in conf if len(c)==2 and c<=set(live)}
assert len(live)==58 and len(pairs)==52 and all(
    not c<=set(live) or any(t in pairs for t in combinations(sorted(c),2))
    for c in conf)
C=[[-i-1,-j-1] for i,j in pairs]
pv={}; top=len(P)
for i in live:
    row=[]
    for s in pages[i]:
        top+=1; pv[i,s]=top; row.append(top); C.append([-top,i+1])
    C.append([-i-1,*row])
    if len(row)==2: C.append([-row[0],-row[1]])
for i,j in combinations(live,2):
    if cross(*P[i][:2],*P[j][:2]):
        for s in set(pages[i])&set(pages[j]): C.append([-pv[i,s],-pv[j,s]])

a,b=17,7
def ok(x,y,L):
    d=(x-y)%a; h=max(0,b-min(d,a-d))
    return (h==0, a+h>=3*b, a-h>=2*b)[L-1]
ends=[[] for _ in range(n)]; required=[[] for _ in range(n)]
for u in range(n):
    for v in range(u+1,n):
        opts=[i for i in live if P[i][:2]==(u,v)]
        if opts:
            tab=[sum(1<<i for i in opts if not ok(0,s,P[i][2])) for s in range(a)]
            ends[v].append((u,tab))
for _,u,v,L in seed: required[v].append((u,L))
needed=sum(1<<P.index((u,v,L)) for _,u,v,L in extra)
profiles=set(); small=None; count=0
def rec(xs,bad):
    global small,count
    j=len(xs)
    if j==n:
        if not ok(xs[-1],0,1): return
        profiles.add(bad); count+=1
        if small is None and not bad&needed: small=tuple(xs)
        return
    for step in (7,8,9,10):
        if j==1 and step>8: continue
        v=(xs[-1]+step)%a
        if not all(ok(xs[u],v,L) for u,L in required[j]): continue
        m=bad
        for u,tab in ends[j]: m |= tab[(v-xs[u])%a]
        rec(xs+[v],m)
rec([0],0)
mins=[]
for m in sorted(profiles,key=lambda x:(x.bit_count(),x)):
    if not any((x&m)==x for x in mins): mins.append(m)
with Solver(name="g4",bootstrap_with=C) as sol:
    for m in mins: sol.add_clause([i+1 for i in live if m>>i&1])
    result=sol.solve()
print("17/7 circular rim laws:",count,"profiles",len(profiles),
      "minimal profiles",len(mins),"qualifying graph avoiding all?",result,flush=True)
if small is not None:
    print("extremizer rim interval starts (mod 17, length 7):",small)
    assert all(ok(small[u],small[v],L) for _,u,v,L in seed+extra)
else:
    # Produce a sparse exact upper certificate even if intervals do not suffice.
    states=[m for m in range(4096) if not m&((m<<1 & 4095)|m>>11)
            and not(m&1 and m&8)]
    V=np.array([[m>>i&1 for m in states] for i in range(n)])
    rows=[]; rhs=[]
    for _,u,v,L in seed+extra:
        if L!=1:
            rows.append((1 if L==3 else -1)*V[u]*V[v])
            rhs.append(3 if L==3 else -4)
    B=np.array(rows)
    ans=linprog(np.zeros(len(states)),A_eq=np.vstack([np.ones(len(states)),V]),
                b_eq=[17]+[7]*12,A_ub=B,b_ub=rhs,bounds=(0,None),method="highs-ds")
    assert ans.success
    q=[Fraction(float(x)).limit_denominator(100000) for x in ans.x]
    d=lcm(*(x.denominator for x in q))
    x=np.array([int(t*d) for t in q],dtype=object)
    assert min(x)>=0 and sum(x)==17*d and all(V@x==7*d) and all(B@x<=d*np.array(rhs))
    print("exact (17d:7d) extremizer rim traces: d =",d,
          "nonzero (bitmask,multiplicity)",[(s,z) for s,z in zip(states,x) if z])
```
