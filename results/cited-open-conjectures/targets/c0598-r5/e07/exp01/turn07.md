```python
from itertools import combinations, permutations
from collections import Counter
from time import monotonic
from pysat.solvers import Solver

# Test an unbounded-order bottleneck: can all four openings Q\{i}
# have a unique winning robber vertex? This does NOT assume that every
# private vertex is winning. Also test the stronger singleton-private case.
def bits(x):
    while x:
        b = x & -x
        yield b.bit_length()-1
        x ^= b

def add(G,m):
    return tuple(v | (((m>>i)&1)<<len(G)) for i,v in enumerate(G))+(m,)

def paths(G, limit=1):
    out=[]
    def grow(p,left):
        for j in bits(G[p[-1]] & left):
            if len(p)==5:
                if p[0]<j:
                    out.append(p+(j,))
            else:
                grow(p+(j,),left & ~G[p[-1]])
            if len(out)>=limit: return
    for i in range(len(G)):
        grow((i,),((1<<len(G))-1)^(1<<i))
        if len(out)>=limit: break
    return out

def make_seed(z):
    Q=[0]*4
    for k,(i,j) in enumerate(combinations(range(4),2)):
        if z>>k&1:
            Q[i]|=1<<j
            Q[j]|=1<<i
    G=tuple(Q)
    # The four Q-triple openings can switch to each other in one cop move
    # (slide along a path in Q). Unique winning replies therefore form K4.
    for i in range(4):
        G=add(G,(1<<i)|(((1<<i)-1)<<4))
    return G

def test(z, private_unique, deadline):
    G=make_seed(z)
    def legal(C,D):
        return any(all(x==y or (G[x]>>y&1) for x,y in zip(C,p))
                   for p in permutations(D))
    O=[tuple(j for j in range(4) if j!=i) for i in range(4)]
    assert all(legal(C,D) for C in O for D in O)
    if paths(G):
        print(z,"base impossible",flush=True)
        return
    singles=[m for m in range(256) if m&15 and not paths(add(G,m))]
    obs=[]
    for a,b in combinations(range(4),2):
        # Keep only anchor pairs that dominate Q. Then a safe reply is
        # outside Q. It cannot be one of r_0,...,r_3 since r_l guards all.
        if (G[a]|G[b]|1<<a|1<<b)&15 != 15: continue
        for l in range(4):
            D=(a,b,4+l)
            js=[i for i in range(4) if legal(O[i],D)]
            if not js: continue
            assert l not in js
            # From ANY one of the indicated unique winners, force a reply
            # to D. Reversibility and uniqueness force it adjacent to EVERY
            # r_j for a return move to O[j], not just its predecessor.
            req=sum(1<<(4+j) for j in js)
            avoid=(1<<a)|(1<<b)|(1<<(4+l))
            opts=tuple(m for m in singles if m&req==req and not m&avoid and
                       (not private_unique or (m&15).bit_count()>=2))
            obs.append(((a,b,l,tuple(js)),opts))
    flag="unique private" if private_unique else "unique winning"
    print("Q",z,flag,"obligations",len(obs),"domain sizes",
          dict(sorted(Counter(len(o) for _,o in obs).items())),flush=True)
    for desc,o in obs:
        if not o:
            print("  excluded by single obligation",desc,flush=True)
            return
    # First try to exhibit a small incompatibility certificate. For two
    # distinct required replies either adjacency is possible a priori. If
    # the replies coincide, represent them by adjacent true twins instead.
    cache={}
    def pair(m,v):
        key=tuple(sorted((m,v)))
        if key not in cache:
            H=add(G,m)
            cache[key]=tuple(e for e in (0,1) if not paths(add(H,v|(e<<8))))
        return cache[key]
    for j,(d2,o2) in enumerate(obs):
        for d1,o1 in obs[:j]:
            if not any(pair(m,v) for m in o1 for v in o2):
                print("  excluded by incompatible obligations",d1,o1,d2,o2,flush=True)
                return
    # Name one witness per obligation; cloning coincident outside witnesses
    # as true twins preserves induced-P6 exclusion. Domains were computed
    # on the named base only, so retaining a model is not an evasion proof.
    n=8+len(obs)
    ed=list(combinations(range(n),2))
    eid={e:i+1 for i,e in enumerate(ed)}
    def e(i,j): return eid[tuple(sorted((i,j)))]
    cls=[]
    nxt=len(ed)
    act=[]
    sel=[]
    for i,j in combinations(range(8),2):
        cls.append([e(i,j) if G[i]>>j&1 else -e(i,j)])
    for j,(_,opts) in enumerate(obs):
        nxt+=1
        act.append(nxt)
        vs=[]
        for m in opts:
            nxt+=1
            vs.append(nxt)
            for i in range(8):
                cls.append([-nxt,e(i,8+j) if m>>i&1 else -e(i,8+j)])
        sel.append(vs)
        cls.append([-act[-1]]+vs)
    for i,j in combinations(range(len(obs)),2):
        for s,m in zip(sel[i],obs[i][1]):
            for t,v in zip(sel[j],obs[j][1]):
                ok=pair(m,v)
                if len(ok)<2:
                    cls.append([-s,-t]+([e(8+i,8+j) if ok[0] else -e(8+i,8+j)] if ok else []))
    cuts=0
    models=0
    with Solver(name='g4',bootstrap_with=cls) as S:
        while monotonic()<deadline:
            S.conf_budget(3000)
            res=S.solve_limited(assumptions=act)
            if res is None: continue
            if not res:
                core=set(S.get_core() or [])
                print("  excluded jointly; sufficient obligations",
                      [desc for a,(desc,_) in zip(act,obs) if a in core],
                      "models",models,"path cuts",cuts,flush=True)
                return
            models+=1
            pos=set(S.get_model())
            A=[0]*n
            for (i,j),v in eid.items():
                if v in pos:
                    A[i]|=1<<j
                    A[j]|=1<<i
            ps=paths(A,300)
            if not ps:
                print("  simultaneously realizable; n",n,"edges",sum(map(int.bit_count,A))//2,
                      "models",models,"path cuts",cuts,"adjacency rows",tuple(A),flush=True)
                return
            for p in ps:
                S.add_clause([(-1 if j==i+1 else 1)*e(p[i],p[j])
                              for i,j in combinations(range(6),2)])
            cuts+=len(ps)
    print("  budget reached; unresolved, models",models,"path cuts",cuts,flush=True)

end=monotonic()+274
for z in (30,63,7,15,31):
    for mode in (False,True):
        test(z,mode,min(end,monotonic()+25))
```
