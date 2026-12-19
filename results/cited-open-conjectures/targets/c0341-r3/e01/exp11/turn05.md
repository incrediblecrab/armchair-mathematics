```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22

start = monotonic()
rim = ([(x,0) for x in range(4)] + [(4,y) for y in range(4)]
       + [(x,4) for x in range(4,0,-1)] + [(0,y) for y in range(4,0,-1)])
M = [frozenset((i+s)%16 for i in b)
     for b in [(0,5,10,12,14),(0,5,7,12,14)] for s in range(16)]
mb = [sum(1<<i for i in m) for m in M]
rx = [M.index(frozenset((4-i)%16 for i in m)) for m in M]
ry = [M.index(frozenset((12-i)%16 for i in m)) for m in M]

# Unrestricted period two: all four tile masks are independent choices.
def colmap(c, x, y):
    i,j = divmod(c,32)
    if x: i,j = rx[i],rx[j]
    if y: i,j = ry[j],ry[i]
    return 32*i+j
maps = [[colmap(c,x,y) for c in range(1024)] for x,y in [(1,0),(0,1),(1,1)]]
def representatives():
    for a in range(1024):
        for b in range(a,1024):
            q=(a,b)
            images={q}
            for f in maps:
                c,d=f[a],f[b]
                z=(c,d) if c<=d else (d,c)
                if z<q: break
                images.add(z)
            else:
                yield divmod(a,32)+divmod(b,32), len(images)*(1+(a!=b))

# Base edges are the subdivided grid. For each phase position, store hub
# IDs and its 16 potential neighbors. A torus is used ONLY as a color target.
def geometry(repeats=(1,), height=2, wrap_y=False):
    ids={}; E=set(); H=[[] for _ in range(4)]
    for q,r in enumerate(repeats,1):
        width=8*r
        def v(x,y):
            x%=width
            if wrap_y: y%=4*height
            key=(q if x else 0,x,y)
            if key not in ids: ids[key]=len(ids)
            return ids[key]
        for c in range(2*r):
            X=4*c
            for y in range(4*height):
                E.add(tuple(sorted((v(X,y),v(X,y+1)))))
            for y in range(0,4*height+1,4):
                for i in range(4):
                    E.add(tuple(sorted((v(X+i,y),v(X+i+1,y)))))
            for j in range(height):
                H[2*(c%2)+j%2].append((v(X+2,4*j+2),
                                        tuple(v(X+x,4*j+y) for x,y in rim)))
    return ids, E, H

# Any odd cycle of length <=5 uses one or two hubs. With one hub its
# terminals are joined by a 1- or 3-step base walk. With two hubs they
# share a terminal and a pair of their terminals is adjacent.
def odd_test(data):
    ids,E,H=data
    adj=[0]*len(ids)
    for u,v in E:
        adj[u]|=1<<v; adj[v]|=1<<u
    def nbr(z):
        t=0
        while z:
            b=z&-z; z-=b; t|=adj[b.bit_length()-1]
        return t
    hubs=[]; bad1=[set() for _ in H]; bad2={}
    for j,copies in enumerate(H):
        for h,R in copies:
            B=[sum(1<<R[i] for i in m) for m in M]
            N=list(map(nbr,B))
            assert all(not x&y for x,y in zip(B,N))
            bad1[j].update(k for k in range(32) if B[k]&nbr(nbr(N[k])))
            hubs.append((j,B,N))
    for (j,B,N),(k,D,_) in combinations(hubs,2):
        bad={(u,v) for u in range(32) for v in range(32)
             if B[u]&D[v] and N[u]&D[v]}
        if j==k: bad1[j].update(u for u,v in bad if u==v)
        elif bad: bad2.setdefault((j,k),set()).update(bad)
    def girth(a):
        if any(a[j] in bs for j,bs in enumerate(bad1)): return 5
        if any((a[j],a[k]) in bs for (j,k),bs in bad2.items()): return 5
        return 7  # both base masks have a five-edge rim gap, giving a 7-cycle
    return girth

@lru_cache(None)
def admits(banned):
    return tuple(i for i in range(32) if not mb[i]&banned)

class Color:
    def __init__(self,data,pet):
        self.ids,self.E,self.H=data; self.pet=pet
        n=len(self.ids)
        def V(u,i): return 1+5*u+i
        self.guards=[[5*n+1+16*j+i for i in range(16)] for j in range(4)]
        cnf=[]
        for u in range(n):
            X=[V(u,i) for i in range(5)]
            if pet:
                cnf.extend([x for x in X if x!=y] for y in X)
                cnf.extend([-x,-y,-z] for x,y,z in combinations(X,3))
            else:
                cnf.append(X); cnf.extend([-x,-y] for x,y in combinations(X,2))
        def edge(u,v,prefix):
            for i in range(5):
                cnf.append(prefix+([-V(u,i),-V(v,i)] if pet else
                                   [-V(u,i),V(v,(i-1)%5),V(v,(i+1)%5)]))
        for u,v in self.E: edge(u,v,[])
        for j,copies in enumerate(self.H):
            for h,R in copies:
                for i,v in enumerate(R): edge(h,v,[-self.guards[j][i]])
        u=self.ids[0,0,0]; v=self.ids[0,0,1]
        cnf.extend([[V(u,0)],[V(u,1)],[V(v,2)],[V(v,3)]] if pet else
                   [[V(u,0)],[V(v,1)]])
        self.s=Minisat22(bootstrap_with=cnf)
        self.index=[[0]*32 for _ in range(4)]
        self.models=0
    def solve(self,a,budget=1800,force=False):
        if not force and (self.index[0][a[0]] & self.index[1][a[1]]
                          & self.index[2][a[2]] & self.index[3][a[3]]):
            return True
        assumptions=[self.guards[j][i] for j,k in enumerate(a) for i in M[k]]
        self.s.conf_budget(budget)
        res=self.s.solve_limited(assumptions=assumptions)
        if res is not True: return res
        m=set(self.s.get_model())
        colors=[]
        for u in range(len(self.ids)):
            X=[i for i in range(5) if 5*u+1+i in m]
            assert len(X)==(2 if self.pet else 1)
            colors.append(sum(1<<i for i in (X if self.pet else [X[0],(X[0]+2)%5])))
        assert all(not colors[u]&colors[v] for u,v in self.E)
        for j,copies in enumerate(self.H):
            banned=0
            for h,R in copies:
                banned |= sum(1<<i for i,v in enumerate(R) if colors[h]&colors[v])
            accepted=admits(banned)
            assert a[j] in accepted
            for i in accepted: self.index[j][i] |= 1<<self.models
        self.models+=1
        return colors if force else True

one=geometry(); two=geometry((2,)); glued=geometry((2,3))
g1=odd_test(one); g2=odd_test(two)
# For r>=2 the width is >=16. Each edge moves <=2 horizontally, so no
# closed walk of length <=5 can wind; g2 settles every such repeat.
solvers=[Color(g,p) for g in (one,glued) for p in (False,True)]

# Recheck the strongest earlier constant-column example by an independent
# integer recurrence, and print an explicit coloring in the same vertex order.
a=(0,6,0,6)
ids,E,H=one
order=[]
for c in range(2):
    X=4*c
    def idxy(x,y):
        x%=8
        return ids[1 if x else 0,x,y]
    order += ([idxy(X+4,y) for y in range(9)]
              +[idxy(X+i,y) for y in (0,4,8) for i in (1,2,3)]
              +[idxy(X+2,y) for y in (2,6)])
w=[0,1,1,1,2,0,1,1,1,0,0,0,0,0,0,1,0,0,1,2]*2
assert len(set(order))==len(ids)==len(w)
EE=set(E)
for k,copies in zip(a,H):
    for h,R in copies: EE.update(tuple(sorted((h,R[i]))) for i in M[k])
adj=[0]*len(w)
for u,v in EE:
    i,j=order.index(u),order.index(v)
    adj[i]|=1<<j; adj[j]|=1<<i
@lru_cache(None)
def mwis(s):
    if not s: return 0
    b=s&-s; i=b.bit_length()-1
    return max(mwis(s^b),w[i]+mwis((s^b)&~adj[i]))
cc=solvers[0].solve(a,force=True)
print("constant (0,6), repeats 2: odd girth, W, A, (5:2) color bitmasks",
      g1(a),sum(w),mwis(sum(1<<i for i,t in enumerate(w) if t)),[cc[i] for i in order],
      flush=True)

stats=Counter(); raw=Counter(); valid=[]; pending=[]
for a,mult in representatives():
    if sum(stats.values())%1024==0 and monotonic()-start>200: break
    small,large=g1(a),g2(a)
    if large<7:
        assert small<7
        key="ineligible all r"
    else:
        valid.append((a,mult))
        for j,solver in enumerate(solvers):
            if solver.solve(a):
                key=("r1 C5","r1 Petersen","r23 C5","r23 Petersen")[j]
                if j>=2 and small==7: pending.append((a,"r1"))
                break
        else:
            key="unresolved"; pending.append((a,"all"))
        key=(small,key)
    stats[key]+=1; raw[key]+=mult
print("unrestricted 2x2 cylinder classes",dict(stats),"raw arrays",dict(raw),
      "raw total",sum(raw.values()),"unresolved",len(pending),pending[:3],
      "seconds",round(monotonic()-start,1),flush=True)

# Test how many of the same arrays also have colorings periodic vertically.
# Such a checked quotient colors planar cylinders of ANY open height when
# the pair of rows repeats, regardless of odd girth; no torus is a candidate.
tor=[Color(geometry(height=h,wrap_y=True),p) for h in (2,4) for p in (False,True)]
st=Counter(); rt=Counter()
for i,(a,mult) in enumerate(valid):
    if i%64==0 and monotonic()-start>265: break
    for j,solver in enumerate(tor):
        if solver.solve(a,750):
            key=("height2 C5","height2 Petersen","height4 C5","height4 Petersen")[j]
            break
    else: key="not certified"
    st[key]+=1; rt[key]+=mult
print("arbitrary-height extension, classes",dict(st),"raw",dict(rt),
      "remaining",len(valid)-sum(st.values()),"seconds",round(monotonic()-start,1))
```
