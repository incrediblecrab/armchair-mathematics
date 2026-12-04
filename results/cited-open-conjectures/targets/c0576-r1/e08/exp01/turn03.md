```python
from itertools import combinations, permutations, product
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix
import networkx as nx

def mask(s): return sum(1 << (int(x)-1) for x in s)
def name(s): return ''.join(str(i+1) for i in range(8) if s >> i & 1)
def sub(s,t): return s&t == s

E=255
A,B=map(mask,('15','37'))
pt=[1<<i for i in range(8)]
L=[s for s in range(256) if s.bit_count()==2]
pair=list(map(mask,('15','26','37','48')))
quad=[s|t for s,t in combinations(pair,2) if s|t!=A|B]
H=sorted(quad+[s for s in range(256) if s.bit_count()==3 and not any(sub(s,t) for t in quad)])
F=[0]+pt+L+H+[E]
var=[s for s in L if s not in (A,B)]+H
idx={s:i for i,s in enumerate(var)}
n=len(var)
rows=set()
strict=0
for u in F:
    for g in F:
        if u==g or not sub(u,g): continue
        strict+=1
        blocks=[s^u for s in F if u!=s!=g and sub(u,s) and sub(s,g)]
        def gen(rest):
            if not rest:
                yield ()
                return
            p=rest&-rest
            for z in blocks:
                if z&p and sub(z,rest):
                    for tail in gen(rest^z): yield (z|u,)+tail
        for ss in gen(u^g):
            d=Counter(ss); d[g]-=1; d[u]-=len(ss)-1
            rows.add(tuple(sorted((s,k) for s,k in d.items() if k)))
def slope(r,t): return sum(k for s,k in r if sub(t,s))
tight=sorted({(tuple((idx[s],k) for s,k in r if s in idx),-3*dict(r).get(E,0))
              for r in rows if slope(r,A)==slope(r,B)==0}-{((),0)})
print('flats, strict intervals, distinct partition rows, tight residual rows:',
      len(F),strict,len(rows),len(tight),flush=True)
mat=np.zeros((len(tight),n),dtype=np.int16)
rhs=np.array([b for r,b in tight])
for j,(r,b) in enumerate(tight):
    for i,k in r: mat[j,i]=k
M=csr_matrix(mat)
group=[]
for sw,ot in product(range(2),repeat=2):
    order=[2,1,0,3] if sw else [0,1,2,3]
    if ot: order[1],order[3]=order[3],order[1]
    for flips in product(range(2),repeat=4):
        ip=[1<<(order[i%4]+4*((i//4)^flips[i%4])) for i in range(8)]
        group.append(tuple(sum(ip[i] for i in range(8) if s>>i&1) for s in range(256)))
assert all({p[s] for s in F}==set(F) and {p[A],p[B]}=={A,B} for p in group)

def certbound(j,sg):
    obj=np.zeros(n,dtype=int); obj[j]=sg
    res=linprog(-obj,A_ub=M,b_ub=rhs,bounds=(None,None),method='highs')
    if not res.success: return None
    d={i:Fraction(float(-x)).limit_denominator(10000) for i,x in enumerate(res.ineqlin.marginals) if abs(x)>1e-8}
    lhs=Counter()
    for i,w in d.items():
        assert w>=0
        for a,k in tight[i][0]: lhs[a]+=w*k
    assert all(lhs[a]==obj[a] for a in range(n))
    return sum(int(rhs[i])*w for i,w in d.items()), len(d)
seen=set()
for s in var:
    if s in seen: continue
    orbit={p[s] for p in group}; seen.update(orbit)
    lo,hi=certbound(idx[s],-1),certbound(idx[s],1)
    print('orbit representative, size, certified range, dual support sizes:',
          name(s),len(orbit),None if lo is None else -lo[0],None if hi is None else hi[0],
          None if lo is None else lo[1],None if hi is None else hi[1],flush=True)
    assert lo is not None and hi is not None and lo[0]<=0 and hi[0]<=3

touch=[[] for i in var]
for j,(r,b) in enumerate(tight):
    for i,k in r: touch[i].append(j)
def prop(forced,cap=()):
    lo=[0]*n; hi=[3]*n
    for i,v in forced: lo[i]=max(lo[i],v)
    for i,v in cap: hi[i]=min(hi[i],v)
    if any(a>b for a,b in zip(lo,hi)): return None
    q=deque(range(len(tight))); todo=set(q)
    while q:
        j=q.popleft(); todo.remove(j)
        r,b=tight[j]
        slack=b-sum(k*(lo[i] if k>0 else hi[i]) for i,k in r)
        if slack<0: return None
        for i,k in r:
            if k>0:
                x=lo[i]+slack//k
                if x>=hi[i]: continue
                hi[i]=x
            else:
                x=hi[i]-slack//(-k)
                if x<=lo[i]: continue
                lo[i]=x
            for h in touch[i]:
                if h not in todo: q.append(h); todo.add(h)
    return lo,hi

# Symmetry-reduced pair tests; incompatibility here is a necessary-condition proof,
# not a claim that the surviving pairs have nef witnesses.
orbit_actions=[tuple(idx[p[s]] for s in var) for p in group]
G=nx.Graph(); G.add_nodes_from(range(n))
cache={}
for i,j in combinations(range(n),2):
    key=min(tuple(sorted((p[i],p[j]))) for p in orbit_actions)
    if key not in cache: cache[key]=prop([(key[0],2),(key[1],2)]) is not None
    if cache[key]: G.add_edge(i,j)
print('tested pair orbits, compatible heavy-coordinate pairs:',len(cache),G.number_of_edges())
for label,nodes in [('lines',range(26)),('planes',range(26,n)),('all',range(n))]:
    cl=Counter(map(len,nx.find_cliques(G.subgraph(nodes))))
    print(label,'maximal compatible clique size histogram',sorted(cl.items()),flush=True)
for T in (A,B):
    through=[s for s in H if sub(T,s)]
    remote=[s for s in L if s not in (A,B) and not any(sub(s,h) for h in through)]
    ids=[idx[s] for s in through+remote]
    cl=list(nx.find_cliques(G.subgraph(ids)))
    print('m_'+name(T),'coordinates',len(ids),'largest pair-compatible supports',max(map(len,cl)),
          'histogram',sorted(Counter(map(len,cl)).items()))
```

