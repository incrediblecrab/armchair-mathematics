```python
from itertools import combinations, permutations, product
from time import monotonic
from pysat.solvers import Solver

start = monotonic()
patterns = set(product(range(6), repeat=4))
A = (3, 12)  # Two disjoint two-element palettes on alternating seam vertices.
perms = list(permutations(range(5)))
def permute(z, pi):
    return sum(1 << pi[i] for i in range(5) if z >> i & 1)
def transform(P, pi):
    return tuple(permute(z, pi) for z in P)
states = sorted({transform(A, pi) for pi in perms})
fixA = [pi for pi in perms if transform(A, pi) == A]
to = {B: next(pi for pi in perms if transform(A, pi) == B) for B in states}
rep = {B: min(transform(B, pi) for pi in fixA) for B in states}

def tile(a, g):
    b, p, H = 6-a, 6+g, 6+2*g
    V = set(product(range(p+1), range(H+1)))
    edge = lambda u,v: tuple(sorted((u,v)))
    E = {edge((x,y),(x+1,y)) for x,y in V if x<p}
    E.update(edge((x,y),(x,y+1)) for x,y in V if y<H)
    D = []
    rim = ([(x,0) for x in range(b)] + [(b,y) for y in range(a)] +
           [(x,a) for x in range(b,0,-1)] + [(0,y) for y in range(a,0,-1)])
    for j in range(4):
        def f(x,y):
            for _ in range(j): x,y = 6-y,x
            return x,y+g
        V.difference_update(f(x,y) for x in range(1,b) for y in range(1,a))
        E.difference_update(edge(f(x,y),f(x+1,y)) for x in range(b) for y in range(1,a))
        E.difference_update(edge(f(x,y),f(x,y+1)) for x in range(1,b) for y in range(a))
        D.append([edge(f(*rim[i]),f(*rim[i+6])) for i in range(6)])
    assert all(u in V and v in V for u,v in E)
    return p,H,V,E,D

# One open tile with prescribed left/right seams; or rings of 2 and 3
# copies sharing one freely colored seam. The latter is a certificate
# device only; the candidate graphs themselves are the individual rings.
def instance(T, right=None):
    p,H,V,E,D = T
    index = {}
    def idx(v):
        return index.setdefault(v,len(index))
    edges=set()
    ds=[[set() for _ in range(6)] for _ in range(4)]
    for r in ((0,) if right is not None else (2,3)):
        for t in range(max(r,1)):
            def f(v):
                x,y=v
                if not r: return idx((0,x,y))
                x=(p*t+x)%(p*r)
                return idx((r if x else 0,x,y))
            for v in sorted(V): f(v)
            edges.update(tuple(sorted((f(u),f(v)))) for u,v in E)
            for j in range(4):
                for i,(u,v) in enumerate(D[j]):
                    ds[j][i].add(tuple(sorted((f(u),f(v)))))
    pins={}
    if right is not None:
        for x,S in ((0,A),(p,right)):
            for y in range(H+1): pins[index[0,x,y]]=S[y%2]
    else:
        for y in range(2): pins[index[0,0,y]]=A[y]
    return len(index),edges,ds,pins

def classify(inst, wanted, deadline):
    n,E,D,pins=inst
    var=lambda u,c:1+5*u+c
    act=lambda j,i:1+5*n+6*j+i
    C=[]
    for u in range(n):
        X=[var(u,c) for c in range(5)]
        C.extend(combinations(X,4))
        C.extend(tuple(-v for v in Y) for Y in combinations(X,3))
    for u,v in E:
        C.extend((-var(u,c),-var(v,c)) for c in range(5))
    for j in range(4):
        for i in range(6):
            for u,v in D[j][i]:
                C.extend((-act(j,i),-var(u,c),-var(v,c)) for c in range(5))
    for u,z in pins.items():
        C.extend((var(u,c),) for c in range(5) if z>>c&1)
    left=set(wanted); yes=set(); no=set(); calls=0
    with Solver(name='g4',bootstrap_with=C) as S:
        while left and monotonic()<deadline:
            s=min(left)
            S.conf_budget(6000)
            ok=S.solve_limited(assumptions=[act(j,i) for j,i in enumerate(s)])
            calls+=1
            if ok is None:
                left.remove(s)
            elif ok is False:
                core=[divmod(v-1-5*n,6) for v in (S.get_core() or [])]
                ruled={z for z in wanted if all(z[j]==i for j,i in core)}
                assert s in ruled and not(ruled&yes)
                no.update(ruled); left.difference_update(ruled)
            else:
                model={v for v in S.get_model() if v>0}
                P=[sum(1<<c for c in range(5) if var(u,c) in model) for u in range(n)]
                assert all(z.bit_count()==2 for z in P)
                assert all(P[u]==z for u,z in pins.items())
                assert all(not(P[u]&P[v]) for u,v in E)
                opts=[[i for i in range(6) if all(not(P[u]&P[v]) for u,v in D[j][i])]
                      for j in range(4)]
                good=set(product(*opts))&wanted
                assert s in good and not(good&no)
                yes.update(good); left.difference_update(good)
    return yes,no,wanted-yes-no,calls

def pathcert(neighbors):
    # Return two closed seam walks with common base and lengths 2 and 3.
    back={B for B in states if A in neighbors[B]}
    p2=sorted(neighbors[A]&back)
    p3=sorted((B,C) for B in neighbors[A] for C in neighbors[B]&back)
    return (p2[0],*p3[0]) if p2 and p3 else None

for a,g in [(1,0),(3,1),(2,0),(3,0),(2,1),(1,1)]:
    if monotonic()>start+236: break
    T=tile(a,g)
    base={}
    calls=0
    for B in sorted(set(rep.values())):
        y,n,u,c=classify(instance(T,B),patterns,min(start+242,monotonic()+14))
        base[B]=y; calls+=c
    adj={B:{transform(C,to[B]):base[rep[C]] for C in states} for B in states}
    common={B:{C for C in states if adj[B][C]==patterns} for B in states}
    commoncert=pathcert(common)
    print("a,g",a,g,"single-tile transition classes (right seam, number of patterns with witness)",
          [(B,len(base[B])) for B in sorted(base)],"calls",calls,flush=True)
    print("universal 2/3 walks [A->B->A; A->C->D->A]:",commoncert,flush=True)
    if commoncert:
        print("all 1296 choices, EVEN IF DIFFERENT at each tile, all r>=2",flush=True)
        continue
    rem=set()
    for s in patterns:
        N={B:{C for C in states if s in adj[B][C]} for B in states}
        if not pathcert(N): rem.add(s)
    print("constant patterns with alternating-seam 2+3 certificates",1296-len(rem),flush=True)
    if rem:
        y,n,u,c=classify(instance(T),rem,min(start+264,monotonic()+32))
        print("remaining constant patterns with freely shared seam: certified/incompatible/unknown",
              len(y),len(n),len(u),"calls",c,"remaining examples",sorted(n|u)[:6],flush=True)
print("seconds",round(monotonic()-start,2))
```
