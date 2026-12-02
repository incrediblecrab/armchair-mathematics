```python
from pathlib import Path
from itertools import product
from functools import lru_cache
import numpy as np
import networkx as nx

src = r'''
from itertools import product
from functools import lru_cache
import numpy as np

@lru_cache(None)
def base(k):
    V = np.array([v for v in range(1<<k) if not v&(v>>1)&(v>>2)], np.int32)
    U = np.repeat(np.arange(4,dtype=np.int32),len(V))
    V = np.tile(V,4)
    ids = np.full(4<<k,-1,np.int32)
    ids[(U<<k)+V] = np.arange(len(U))
    edges = []
    for a,b in product(range(2),repeat=2):
        X,Y = 2*U+a,2*V+b
        p = np.flatnonzero(((X&7)!=7)&((Y&7)!=7)).astype(np.int32)
        q = ids[((X[p]&3)<<k)+(Y[p]&((1<<k)-1))]
        edges.append((p,q,X[p],Y[p],a,b))
    return len(V),edges

def test(f,side,steps=64):
    ds = [(d,j if side=='H' else -j-d) for d in (1,2)
          for j in range(len(f)-d) if f[j]==f[j+d]=='1']
    if not ds: return False
    top = max(t for d,t in ds)
    k = max(2,max(top-t+d for d,t in ds))
    n,edges = base(k)
    P,Q,C = [],[],[]
    for p,q,x,y,a,b in edges:
        ok = np.ones(len(p),bool)
        if a:
            for d,t in ds:
                r = top-t
                ok &= ((x&(1<<d))==0)|((y&(1<<r))==0)|((y&(1<<(r+d)))==0)
        P.append(p[ok]); Q.append(q[ok])
        C.append(np.full(ok.sum(),16*a+8*b-15 if side=='H' else 4*a+4*b-5,np.int32))
    P,Q,C = map(np.concatenate,(P,Q,C))
    z = np.zeros(n,np.int32)
    for it in range(steps):
        zz = z.copy()
        np.maximum.at(zz,Q,z[P]+C)
        if np.array_equal(zz,z):
            assert (z[Q]>=z[P]+C).all()
            return True
        z = zz
    return False

def covered(f,R):
    x = int(f,2)
    return any(any(((x>>j)&v)==v for j in range(len(f)-len(w)+1)) for w,v in R)
'''
Path('rowcert.py').write_text(src)
exec(compile(src,'rowcert.py','exec'),globals())

def automaton(R):
    pats = {'111'}
    for w,_ in R:
        for fill in product('01',repeat=w.count('0')):
            it = iter(fill)
            v = ''.join(c if c=='1' else next(it) for c in w)
            if '111' not in v:
                pats.add(v)
    pref = {''}|{w[:i] for w in pats for i in range(1,len(w))}
    G = nx.DiGraph()
    for s in sorted(pref):
        for b in (0,1):
            t = s+str(b)
            if any(t.endswith(w) for w in pats): continue
            while t not in pref: t=t[1:]
            G.add_edge(s,t,bit=b)
    return G

def cyclic_counts(G,m,hlo):
    # Coefficient of x^(m-h) in tr(M(x)^m), with edge weight x for a zero.
    # Each cyclic labelled word has exactly one start state: after the longest
    # pattern length the state is determined entirely by the input suffix.
    stride = m+1
    mask = (1<<(stride*(m-hlo+1)))-1
    total = 0
    for comp in nx.strongly_connected_components(G):
        if len(comp)==1 and not any(G.has_edge(s,s) for s in comp): continue
        states = sorted(comp)
        ids = {s:i for i,s in enumerate(states)}
        incoming = [[(ids[p],int(not G[p][q]['bit'])) for p in G.predecessors(q)
                     if p in comp] for q in states]
        for j in range(len(states)):
            v = [0]*len(states)
            v[j] = 1
            for _ in range(m):
                v = [sum(v[p] if not e else (v[p]<<stride)&mask
                         for p,e in row)&mask for row in incoming]
            total += v[j]
    return [(total>>(stride*(m-h)))&((1<<stride)-1) for h in range(hlo,2*m//3+1)]

rules = {}
for side in ('H','S'):
    R = []
    for n in range(2,13):
        for x in range((1<<(n-1))+1,1<<n,2):
            f = format(x,'b')
            if '111' in f or f>f[::-1] or covered(f,R): continue
            if test(f,side):
                for w in sorted({f,f[::-1]}): R.append((w,int(w,2)))
    rules[side] = R
    print(side,'certified pins:',[w for w,_ in R],flush=True)
Path('rowrules.txt').write_text(repr(rules))
G = automaton(rules['H'])
print('H automaton:',len(G),'states; cyclic SCC sizes:',
      sorted([len(c) for c in nx.strongly_connected_components(G)
              if len(c)>1 or any(G.has_edge(s,s) for s in c)],reverse=True),flush=True)
for m in (128,256):
    print(m,'surviving labelled H counts by increasing h:',
          cyclic_counts(G,m,5*m//8+1),flush=True)
```
