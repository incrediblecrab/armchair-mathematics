```python
from itertools import product, combinations
from functools import cache
from collections import Counter
import networkx as nx
from pysat.solvers import Solver

R = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
T = ((0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),(3,5,7),(3,5,8),(5,7,8))
D = [tuple(R[(i+d*j)%4] for j in range(4)) for i in range(4) for d in (1,-1)]
N = [set() for _ in range(9)]
for h in (R,*H,*T):
    for a,b in zip(h,h[1:]+h[:1]):
        N[a].add(b)
        N[b].add(a)

@cache
def path(t,w):
    i = t%2
    a,x,b,y = w[i:]+w[:i]
    for ms in product(range(4),repeat=1+t//2):
        s = (x,)+ms+(y,)
        if all(j not in (a,b) for j in s) and all(j!=k for j,k in zip(s,s[1:])):
            return True
    return False

def sat(m):
    return 15 if m.bit_count()>=3 else m

def maximal(S):
    keep = []
    for m in sorted(set(S),key=int.bit_count,reverse=True):
        if not any((m|b)==b for b in keep):
            keep.append(m)
    return tuple(sorted(keep))

# Find the least-F length-five example on which the monochromatic-tip
# restriction incorrectly rejects both branches. Then check the actual graph
# without using the transfer code, including every individual guard.
local = {}
inner = sorted(set(range(9))-set(R))
for o,(p,l,q,r) in enumerate(D):
    for qc in (0,1):
        tabs = {(t,u):set() for t,u in product(range(-1,4),repeat=2) if (t,u)!=(-1,-1)}
        for w in product(range(4),repeat=5):
            c = dict(zip(inner,w))
            c.update({p:0,l:2,q:qc,r:2})
            m = [sat(sum(1<<color for color in {c[u] for u in ns})) for ns in N]
            opts = [[-1]+[t for t in range(4) if path(t,tuple(c[v] for v in h))] for h in H]
            for t,u in product(*opts):
                if (t,u)==(-1,-1):
                    continue
                covered = set(H[0] if t!=-1 else ()) | set(H[1] if u!=-1 else ())
                if any(m[v]!=15 for v in inner if v not in covered):
                    continue
                z = 0
                for v in (p,q,l,r):
                    z = 16*z + (15 if v in covered else m[v])
                tabs[t,u].add(z)
        for (t,u),S in tabs.items():
            local[o,t,u,qc] = maximal(S)

@cache
def join(A,B):
    return maximal((sat((a>>12)|(b>>12))<<12) |
                   (sat(((a|b)>>8)&15)<<8) | (a&240) | (b&15)
                   for a in A for b in B if sat((a&15)|((b>>4)&15))==15)

def closes(A):
    return any(m>>8==255 and sat((m&15)|((m>>4)&15))==15 for m in A)

def best(D,k,v):
    if k not in D or v<D[k]:
        D[k]=v

dp,letters = {},{}
for o,t,u,qc in local:
    if qc: continue
    a,b = (local[o,t,u,j] for j in (0,1))
    if -1 in (t,u):
        best(dp,(a,b,False),(1,((o,t,u),)))
    else:
        best(letters,(a,b,True),(o,t,u))
for t in range(4):
    a,b = ((65535,) if path(t,(0,2,q,2)) else () for q in (0,1))
    best(letters,(a,b,False),(8,t,0))
for n in range(2,6):
    nxt = {}
    for (a,b,h),(count,word) in dp.items():
        for (c,d,f),s in letters.items():
            best(nxt,(join(a,c),join(b,d),h or f),(count+int(f),word+(s,)))
    dp=nxt
nF,spec = min(val for (a,b,h),val in dp.items() if h and not closes(a) and not closes(b))
print("n=5 monochromatic-tip false alarm: minimum F count",nF,"ordered spec",spec)
print("D4 index order",D,"; o=8 means ordinary path of type t")

n=5
tips=tuple(range(2,2+n))
G=nx.Graph()
faces=[]
next_id=2+n
def fresh():
    global next_id
    v=next_id
    next_id+=1
    return v
def face(h):
    faces.append(tuple(h))
    G.add_edges_from(zip(h,h[1:]+h[:1]))
def fill(h,t):
    i=t%2
    a,x,b,y=h[i:]+h[:i]
    s=[x]+[fresh() for _ in range(1+t//2)]+[y]
    for v,w in zip(s,s[1:]):
        for z in (a,b):
            g=fresh()
            for u,j in ((z,v),(v,w),(w,z)):
                face((g,u,j))

for i,(o,t,u) in enumerate(spec):
    h=(0,tips[i],1,tips[(i+1)%n])
    if o==8:
        fill(h,t)
        continue
    mp=dict(zip(D[o],h))
    mp.update((v,fresh()) for v in inner)
    for tri in T:
        face(tuple(mp[v] for v in tri))
    for rim,typ in zip(H,(t,u)):
        hh=tuple(mp[v] for v in rim)
        if typ==-1: face(hh)
        else: fill(hh,typ)

edge_faces=Counter(tuple(sorted((v,w))) for h in faces for v,w in zip(h,h[1:]+h[:1]))
assert set(edge_faces.values())=={2} and len(edge_faces)==G.number_of_edges()
assert nx.is_connected(G) and len(G)-len(edge_faces)+len(faces)==2
for v in G:
    link=nx.Graph()
    for h in faces:
        if v in h:
            i=h.index(v)
            link.add_edge(h[i-1],h[(i+1)%len(h)])
    assert nx.is_connected(link) and all(d==2 for _,d in link.degree())
print("actual graph |V|, |E|, face sizes:",len(G),len(edge_faces),dict(Counter(map(len,faces))))
print("outer face:",next(h for h in faces if len(h)==4))

def X(v,c):
    return 4*v+c+1
cnf=[]
colors=range(4)
for v in G:
    cnf.append([X(v,c) for c in colors])
    cnf.extend([-X(v,i),-X(v,j)] for i,j in combinations(colors,2))
    for small in combinations(colors,min(3,G.degree(v))-1):
        cnf.append([X(u,c) for u in G[v] for c in colors if c not in small])
with Solver(name="g3",bootstrap_with=cnf) as solver:
    for q in (0,1):
        witnesses={}
        for w in product((2,3),repeat=n):
            if solver.solve(assumptions=[X(0,0),X(1,q)]+[X(v,c) for v,c in zip(tips,w)]):
                pos=set(solver.get_model())
                c={v:next(i for i in colors if X(v,i) in pos) for v in G}
                counts={v:len({c[u] for u in G[v]}) for v in G}
                assert all(counts[v]>=min(3,G.degree(v)) for v in G)
                witnesses[w]=("".join(str(c[v]) for v in range(len(G))),dict(Counter(counts.values())))
        assert witnesses and (2,)*n not in witnesses and (3,)*n not in witnesses
        print("p=0 q=",q,"all closing {2,3}-tip words:",
              ["".join(map(str,w)) for w in sorted(witnesses)])
        print("first word: full 0-based coloring and neighborhood-color-count histogram:",witnesses[min(witnesses)])
```
