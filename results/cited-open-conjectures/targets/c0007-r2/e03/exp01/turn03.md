```python
from itertools import combinations as C
from collections import Counter
from functools import lru_cache
from hashlib import sha256
from math import comb
import networkx as nx
from pysat.solvers import Solver

def floor_red(n):
    return comb(n-4, 2) if n >= 6 else 0

def check(n,k,mask):
    pairs=list(C(range(n),2))
    red={e for i,e in enumerate(pairs) if mask>>i&1}
    K=sum(all(e in red for e in C(q,2)) for q in C(range(n),k))
    P=sum(not any(e in red for e in ((a,f),(b,f),(b,e),(c,e),(c,d)))
          for a,b,c,d,e,f in C(range(n),6))
    return len(red),K,P

m18=0x10b6fbcd7d6eb15febc2bf3cc0bcff79fdf9c0
assert check(18,4,m18)==(94,0,0)
assert floor_red(13)>13*5//2
V=range(12)
es=list(C(V,2))
v={e:i+1 for i,e in enumerate(es)}
F=[[-v[e] for e in C(q,2)] for q in C(V,3)]
F += [[v[a,f],v[b,f],v[b,e],v[c,e],v[c,d]] for a,b,c,d,e,f in C(V,6)]
cat=[]
with Solver(name='g4',bootstrap_with=F) as s:
    while s.solve():
        pos=set(s.get_model())
        m=sum(1<<i for i in range(66) if i+1 in pos)
        cat.append(m)
        s.add_clause([-(i+1) if m>>i&1 else i+1 for i in range(66)])
assert sha256(b''.join(m.to_bytes(9,'little') for m in sorted(cat))).hexdigest()=='be60421eec8f150935468ab35028216937105a3d56a97c9d44ffae62aa989c06'
assert max(m.bit_count() for m in cat)==29

# Independent counting certificate for N=19. Label the six non-neighbours
# of the degree-12 pivot arbitrarily. Enumerate *all* red graphs H on them.
# D_i counts blue edges from outsider i to the 12 pivot neighbours.
# D_i >= deg_H(i), since total red degree is 12-D_i+deg_H(i) <= 12.
# For a red pair ij, their common red neighbours form a blue clique, so
# D_i+D_j >= 7. For a red triple ijk, D_i+D_j+D_k >= 12.
# For any partition into cliques these lower bounds can be added.
def packed(d,H,k,upper_order):
    n=len(H)
    adj=[sum(1<<u for u in H[i]) for i in range(n)]
    cl={0:0}
    for S in range(1,1<<n):
        b=S&-S
        i=b.bit_length()-1
        T=S^b
        if T in cl and not T&~adj[i]:
            r=S.bit_count()
            if r==k:
                return None
            cl[S]=adj[i].bit_count() if r==1 else max(0,d-upper_order[k-r])
    @lru_cache(None)
    def part(S):
        if not S:
            return 0
        b=S&-S
        return max(lb+part(S^Q) for Q,lb in cl.items() if Q&b and Q&S==Q)
    return part((1<<n)-1)

def valid_pivot_blue(H):
    n=len(H)
    # The pivot is blue to everyone in H. Apply the density cut to it
    # together with every subset of H; this includes the blue-clique test.
    for r in range(5,n+1):
        for S in C(range(n),r):
            if sum(j in H[i] for i,j in C(S,2)) < floor_red(r+1):
                return False
    return True

E6=list(C(range(6),2))
hist=Counter()
discard=Counter()
for mask in range(1<<15):
    H=[set() for _ in range(6)]
    for i,(a,b) in enumerate(E6):
        if mask>>i&1:
            H[a].add(b)
            H[b].add(a)
    if not valid_pivot_blue(H):
        discard['pivot density']+=1
        continue
    L=packed(12,H,4,{1:0,2:5,3:12})
    if L is None:
        discard['red K4 in H']+=1
        continue
    upper=12+29+12*6+mask.bit_count()-L
    hist[upper]+=1
print("N19 all 32768 labelled outsider masks: discarded",dict(discard),
      "remaining by certified red-edge upper bound",sorted(hist.items()),flush=True)
assert sum(discard.values())+sum(hist.values())==32768
assert max(hist)<floor_red(19)
print("N19 checked UNSAT: requires",floor_red(19),"red edges; N18 checked SAT:",
      hex(m18),check(18,4,m18),flush=True)

# Apply the same checked bounds recursively to the smaller pivot cores at
# N25, without assuming all 18-vertex cores have degree 12.
atlas={n:[] for n in range(8)}
for g in nx.graph_atlas_g():
    h=[set(g.neighbors(i)) for i in range(len(g))]
    if valid_pivot_blue(h):
        atlas[len(g)].append(h)
maxorder={1:0,2:5,3:12,4:18}
def core3(d):
    return min(d*d//4,5*d//2,29 if d==12 else 10**6)
def pivot_bound(n,k,d,core_upper):
    b=n-1-d
    outcomes=Counter()
    for H in atlas[b]:
        eh=sum(map(len,H))//2
        L=packed(d,H,k,maxorder)
        if L is None:
            continue
        L=max(L,2*eh)
        # Also sum the full degrees of the core vertices:
        # 2*eA + d + d*b - D <= d*d. Maximize over eA explicitly.
        U=max(d+a+d*b+eh-max(L,2*a+d+d*b-d*d)
              for a in range(floor_red(d),core_upper+1))
        outcomes[min(U,n*d//2)]+=1
    return outcomes
upper4={}
for n in (17,18):
    by_d={}
    for d in range((2*floor_red(n)+n-1)//n,13):
        h=pivot_bound(n,4,d,core3(d))
        by_d[d]=max(h)
    upper4[n]=max(by_d.values())
    print("K4 n",n,"degree-specific red-edge ceilings",by_d,flush=True)
for d in (17,18):
    h=pivot_bound(25,5,d,upper4[d])
    print("K5 N25 pivot d",d,"requires",floor_red(25),
          "outsider isomorphism types by upper bound",sorted(h.items()),flush=True)
```
