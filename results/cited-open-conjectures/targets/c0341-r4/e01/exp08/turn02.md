```python
from itertools import product, combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
def bit(a,r): return (a >> r) & 1
def face(a,b,r):
    return 6 + bit(b,r)-bit(a,r)-bit(b,r+1)+bit(a,r+1)
lens = {(a,b): tuple(face(a,b,r) for r in range(5))
        for a,b in product(range(64),repeat=2)}
succ = {a: tuple(b for b in range(64) if 5 not in lens[a,b]) for a in range(64)}
rev = [int(f'{a:06b}'[::-1],2) for a in range(64)]
def canon(t):
    return min(s[i:]+s[:i] for q in (t,tuple(63-rev[a] for a in t))
               for s in (q,tuple(63-a for a in reversed(q))) for i in range(len(t)))
def templates(p):
    reps = set()
    def visit(t):
        if len(t)==p:
            if t[0] in succ[t[-1]]:
                F = set().union(*(lens[a,t[(j+1)%p]] for j,a in enumerate(t)))
                if {4,7} <= F: reps.add(canon(t))
        else:
            for a in succ[t[-1]]:
                if a>=t[0]: visit(t+(a,))
    for a in range(64): visit((a,))
    return sorted(reps)

# A graph of column types and directed legal juxtapositions. With one node per
# position in t it is the cyclic quotient. With all legal arcs it is a common
# homomorphic image of the corresponding cylinders (not assumed planar).
def make(types, arcs):
    E = set()
    def v(j,r,h): return 12*j+2*r+h
    def add(u,v): E.add(tuple(sorted((u,v))))
    for j,a in enumerate(types):
        for r in range(6):
            add(v(j,r,0),v(j,r,1))
            if r<5: add(v(j,r,bit(a,r)),v(j,r+1,1-bit(a,r+1)))
    F = None
    for j,k in arcs:
        a,b = types[j],types[k]
        for r in range(6):
            add(v(j,r,1),v(k,r,0))
            if F is None and r<5 and face(a,b,r)==7:
                f = []
                for i,s,h,l in ((j,r,bit(a,r),1),(k,r,0,bit(b,r)),
                                (k,r+1,1-bit(b,r+1),0),(j,r+1,1,1-bit(a,r+1))):
                    f.append(v(i,s,h))
                    if h!=l: f.append(v(i,s,l))
                F = tuple(f)
    assert F and len(set(F))==7 and all(tuple(sorted((F[i-1],F[i]))) in E for i in range(7))
    return 12*len(types),sorted(E),F

def sat(G,target,budget):
    n,E,F = G
    q = 7 if target=='C7' else 5
    def x(v,c): return 1+q*v+c
    cl = []
    if target in ('C5','C7'):
        for v in range(n):
            cl.append([x(v,c) for c in range(q)])
            cl.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(q),2))
        for u,v in E:
            cl.extend([-x(u,c),x(v,(c-1)%q),x(v,(c+1)%q)] for c in range(q))
        if q==7:
            cl.extend([x(v,c)] for c,v in enumerate(F))
        else:
            cl.extend(([x(F[0],0)],[x(F[1],1)]))
    else:
        for v in range(n):
            cl.extend([x(v,c) for c in range(5) if c!=d] for d in range(5))
        for u,v in E: cl.extend([-x(u,c),-x(v,c)] for c in range(5))
        cl.extend(([x(F[0],0)],[x(F[0],1)],[x(F[1],2)],[x(F[1],3)]))
    with Solver(name='g3',bootstrap_with=cl) as s:
        s.conf_budget(budget)
        ans = s.solve_limited()
        if ans is not True: return ans,None
        M = set(s.get_model())
    sets = [[c for c in range(q) if x(v,c) in M] for v in range(n)]
    if target in ('C5','C7'):
        f = [S[0] for S in sets]
        assert all((f[u]-f[v])%q in (1,q-1) for u,v in E)
        cert = ''.join(map(str,f))
    else:
        f = [sum(1<<c for c in S[:2]) for S in sets]
        assert all(z.bit_count()==2 for z in f) and all(f[u]&f[v]==0 for u,v in E)
        cert = '.'.join(map(str,f))
    return True,cert

for p in (3,4):
    T = templates(p)
    counts,examples = Counter(),{}
    for t in T:
        if monotonic()-start>215: break
        G = make(t,[(i,(i+1)%p) for i in range(p)])
        outcomes = []
        for target in ('C7','C5','Petersen'):
            ans,cert = sat(G,target,30000)
            outcomes.append((target,ans))
            if ans is True: break
        key = tuple(outcomes)
        counts[key]+=1
        if key not in examples: examples[key]=(t,cert)
    print("p",p,"eligible",len(T),"tested",sum(counts.values()),"classes",dict(counts),
          "first representatives with certificates",examples,flush=True)

for period in (1,2,3):
    if monotonic()-start>237: break
    types = list(range(64))*period
    G = make(types,[(64*j+a,64*((j+1)%period)+b)
                    for j in range(period) for a in range(64) for b in succ[a]])
    ans,cert = sat(G,'Petersen',1500)
    print("universal quotient with phase modulo",period,"n,e",G[0],len(G[1]),
          "verified (5:2) coloring?",ans,"certificate",cert if ans else None,flush=True)
    if period==1 and ans: break
```
