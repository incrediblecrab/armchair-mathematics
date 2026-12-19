```python
from collections import Counter
from functools import cache
from itertools import combinations, product
import numpy as np

def graph(faces):
    g = {}
    for h in faces:
        for u,v in zip(h,h[1:]+h[:1]):
            g.setdefault(u,set()).add(v)
            g.setdefault(v,set()).add(u)
    return g

def orientations(r):
    return [tuple(r[(i+d*j)%4] for j in range(4)) for i in range(4) for d in (1,-1)]

def canon(w):
    order = list(dict.fromkeys(w))
    return tuple(order.index(c) for c in w)

W = list(product(range(4),repeat=4))
pc = np.array([m.bit_count() for m in range(16)],dtype=np.uint8)
U = lambda i:1+i%5
L = lambda i:6+i%5
I = graph([h for i in range(5) for h in
           ((0,U(i),U(i+1)),(U(i),U(i+1),L(i)),(U(i),L(i-1),L(i)),(11,L(i),L(i+1)))])
I[0].remove(1)
I[1].remove(0)
R = (0,2,1,5)
off = sorted(set(I)-set(R))
cuts = [(v,) for v in off if I[v]<=set(off)]
cuts += [(u,v) for u,v in combinations(off,2) if v in I[u] and
         len(I[u]&I[v])==2 and (I[u]&I[v])<=set(off)]
def puncture(k):
    g = {v:set(ns) for v,ns in I.items()}
    if len(k)==1:
        v, = k
        for u in g.pop(v):
            g[u].remove(v)
    else:
        u,v = k
        g[u].remove(v)
        g[v].remove(u)
    return g

# Is the asymmetric return cell transparent even when each of its four
# terminal stars, not just its nonterminal stars, must pass locally?
G = [puncture(k) for k in cuts]
K = np.arange(4**len(off),dtype=np.uint32)
free = {v:((K>>(2*i))&3).astype(np.uint8) for i,v in enumerate(off)}
strong = [set() for _ in cuts]
common_words = {}
for w in sorted(set(map(canon,W))):
    c = {**free,**dict(zip(R,map(np.uint8,w)))}
    b = {v:np.uint8(1)<<col for v,col in c.items()}
    common = np.ones(len(K),dtype=bool)
    counts = []
    for j,g in enumerate(G):
        ok = np.ones(len(K),dtype=bool)
        for v,ns in g.items():
            m = np.uint8(0)
            for u in ns:
                m = m|b[u]
            ok &= pc[m]>=min(3,len(ns))
        common &= ok
        raw = int(ok.sum())
        divisor = 4 if len(cuts[j])==1 else 1
        assert raw%divisor==0
        counts.append(raw//divisor)
        if raw:
            strong[j].add(w)
    js = np.flatnonzero(common)
    witness = None
    if len(js):
        witness = ''.join(str(int(c[v][js[0]] if v in free else c[v])) for v in range(12))
        common_words[w]=witness
    print("rim",''.join(map(str,w)),"min per-cut extensions",min(counts),
          "words working on every cut",len(js),"first",witness)
print("cuts:",cuts,"locally self-sufficient rim orbits per cut:",list(map(len,strong)))

@cache
def path(t,w):
    i = t%2
    a,x,b,y = w[i:]+w[:i]
    for mids in product(range(4),repeat=1+t//2):
        s=(x,)+mids+(y,)
        if all(c not in (a,b) for c in s) and all(j!=k for j,k in zip(s,s[1:])):
            return True
    return False

# Upper bound for the omitted-parity-cell joint relation: F must pass
# only its nonterminal stars; forget the shared tip z and allow any y.
# Lower bound: impose exactly those F tests and require the whole I cell
# to pass locally. If these relations agree, the open relation factors.
rim = (0,2,8,3)
H = ((0,1,7,3),(1,4,8,7))
F = graph((rim,*H,(0,1,6),(0,2,4),(0,4,6),(1,4,6),(2,4,8),
           (3,5,7),(3,5,8),(5,7,8)))
C = ((np.arange(4**9,dtype=np.uint32)[:,None]>>(2*np.arange(9,dtype=np.uint32)))&3).astype(np.uint8)
B = np.uint8(1)<<C
use0 = np.ones(len(C),dtype=bool)
for v in set(F)-set(rim)-set(H[0])-set(H[1]):
    use0 &= pc[np.bitwise_or.reduce(B[:,sorted(F[v])],axis=1)]>=min(3,len(F[v]))
A = np.array([[path(t,w) for w in W] for t in range(4)])
allow = [A[:,sum(C[:,v].astype(np.uint16)*4**(3-i) for i,v in enumerate(h))] for h in H]
fs = Counter()
for t,u in product(range(4),repeat=2):
    use = use0 & allow[0][t] & allow[1][u]
    for p,x,q,z in orientations(rim):
        pair = tuple(sum(1<<int(i) for i in np.unique((4*C[:,x]+C[:,z])[use&(C[:,p]==0)&(C[:,q]==qc)]))
                     for qc in (0,1))
        fs[pair] += 1

for kind in (1,2):
    boxes,miss = Counter(),0
    shortcut = Counter()
    for j,k in enumerate(cuts):
        if len(k)!=kind:
            continue
        for o in orientations(tuple(range(4))):
            def strongI(q,z,y):
                w=[None]*4
                for i,col in zip(o,(0,z,q,y)):
                    w[i]=col
                return canon(w) in strong[j]
            for f,m in fs.items():
                lo,hi=[],[]
                for q in (0,1):
                    X = [x for x in range(4) if (f[q]>>(4*x))&15]
                    hi.append(sum(1<<(4*x+y) for x in X for y in range(4)))
                    lo.append(sum(1<<(4*x+y) for x in X for y in range(4)
                                  if any((f[q]>>(4*x+z))&1 and strongI(q,z,y) for z in range(4))))
                if lo!=hi:
                    miss+=m
                else:
                    boxes[tuple(sum(1<<x for x in range(4) if (h>>(4*x))&15) for h in hi)]+=m
                for t in range(4):
                    # Fix both ends of F to 2. For equal poles try y=2 only;
                    # for unequal poles allow y=2 or 3 as the parity cell needs.
                    both = tuple(bool(f[q]>>(4*2+2)&1) and
                                 any(path(t,(0,2,q,y)) and strongI(q,2,y)
                                     for y in ((2,) if q==0 else (2,3))) for q in (0,1))
                    shortcut[both]+=m
    print("cut size",kind,"exact factorization certificates (equal X mask,unequal X mask) -> specs:",
          sorted(boxes.items()),"uncertified",miss)
    print("fixed-F-tip shortcut (equal,unequal) -> filled specs:",sorted(shortcut.items()))
```
