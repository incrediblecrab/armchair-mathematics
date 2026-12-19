```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
from math import comb
from random import Random
from time import monotonic
import numpy as np
from pysat.card import CardEnc, EncType
from pysat.solvers import Solver

start = monotonic()
rng = Random(42216)
path = ((0,5),(1,5),(1,4),(2,4),(2,3))
seed = int("9983f5ea77f533bddeeffbbbfdff5bfeaea5fbbdbffc2f377f7fffa1def2b8eefef8fff800",16)

def graph(n,m):
    B = np.zeros((n,n),dtype=bool)
    for t,(i,j) in enumerate(combinations(range(n),2)):
        B[i,j] = B[j,i] = not (m>>t&1)
    return B

def mask(B):
    return sum(1<<t for t,p in enumerate(combinations(range(len(B)),2)) if not B[p])

@lru_cache(None)
def subs(n,k):
    return np.array(list(combinations(range(n),k)),dtype=np.int16)

def forbidden(B):
    n = len(B)
    A = subs(n,6)
    return A[np.logical_and.reduce([B[A[:,i],A[:,j]] for i,j in path])]

def direct(B):
    n = len(B)
    red = {p for p in combinations(range(n),2) if not B[p]}
    k = sum(all(p in red for p in combinations(T,2)) for T in combinations(range(n),5))
    p = sum(all((T[i],T[j]) not in red for i,j in path) for T in combinations(range(n),6))
    k6 = sum(all(p not in red for p in combinations(T,2)) for T in combinations(range(n),6))
    print("DIRECT",n,hex(mask(B)),"red K5",k,"/",comb(n,5),"blue AP6",p,"/",comb(n,6),
          "blue K6",k6,flush=True)
    return k,p,k6

@lru_cache(None)
def roles(n):
    five = subs(n,5)
    result = []
    for r in range(6):
        ix = lambda a: a-int(a>r)
        old = [five[:,ix(a)]*n+five[:,ix(b)] for a,b in path if r not in (a,b)]
        nbr = sorted(ix(b if a==r else a) for a,b in path if r in (a,b))
        xy = (five[:,nbr[0]]*n+five[:,nbr[-1]]).astype(np.int32)
        lo = five[:,r-1]+1 if r else np.zeros(len(five),dtype=int)
        hi = five[:,r]+1 if r<5 else np.full(len(five),n+1)
        result.append((old,xy*(n+2)+lo,xy*(n+2)+hi))
    return result

def rowdata(B):
    n = len(B)
    base = []
    for k,color in ((4,False),(5,True)):
        A = subs(n,k)
        ok = np.logical_and.reduce([B[A[:,i],A[:,j]]==color for i,j in combinations(range(k),2)])
        base.extend(((A[ok]+1)*(-1 if color else 1)).tolist())
    # Multiplicity, not just existence: every five-set with the vertex
    # inserted at rank r contributes one AP when its 1 or 2 row bits are blue.
    L = n*n*(n+2)
    diff = np.zeros(L,dtype=np.int32)
    flat = B.ravel()
    for old,lo,hi in roles(n):
        ok = np.logical_and.reduce([flat[z] for z in old])
        diff += (np.bincount(lo[ok],minlength=L)-np.bincount(hi[ok],minlength=L)).astype(np.int32)
    cnt = diff.reshape(n,n,n+2).cumsum(axis=2)
    assert np.min(cnt)==0
    return base,cnt

stats = Counter()
def tryrow(B,base,cnt,gaps,cap):
    n = len(B)
    for pos in gaps:
        C = list(base)
        soft = []
        top = n
        i,j = np.nonzero(cnt[:,:,pos])
        for a,b,w in zip(i.tolist(),j.tolist(),cnt[i,j,pos].tolist()):
            cl = [-a-1] if a==b else [-a-1,-b-1]
            if w>cap: C.append(cl)
            else:
                top+=1
                C.append(cl+[top])
                soft.extend([top]*w)
        if len(soft)>cap:
            C.extend(CardEnc.atmost(soft,bound=cap,top_id=top,encoding=EncType.seqcounter).clauses)
        with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
            s.set_phases([i if rng.random()<.30 else -i for i in range(1,n+1)])
            ans = s.solve()
            stats[n,cap,str(ans)] += 1
            if not ans: continue
            yes = set(s.get_model())
        V = [i for i in range(n+1) if i!=pos]
        G = np.zeros((n+1,n+1),dtype=bool)
        G[np.ix_(V,V)] = B
        G[pos,V] = G[V,pos] = [i+1 in yes for i in range(n)]
        return G
    return None

def delete(B,v):
    keep = [i for i in range(len(B)) if i!=v]
    return B[np.ix_(keep,keep)]

def gaps(n):
    g = list(range(n+1))
    rng.shuffle(g)
    return g

S = graph(25,seed)
bad, = forbidden(S)
roots = [delete(S,v) for v in bad]
D = np.zeros((24,24),dtype=bool)
D[:12,:12] = D[12:,12:] = graph(12,int("55295ebbc1a0570",16))
roots.append(D)

# Exact minimum if attained with cap <=8; otherwise a certified-by-
# enumeration lower cutoff, not an unrestricted nonexistence conclusion.
pool = {}
best = 999
model = None
def save(G):
    global best,model
    P = forbidden(G)
    k = mask(G)
    if len(P)<best:
        K,z,K6 = direct(G)
        assert K==0 and K6==0 and z==len(P)
        best = z
    if not len(P): model = G
    if k not in pool:
        if len(pool)>550:
            old = rng.choice(list(pool))
            del pool[old]
        pool[k] = (G,P)
    return len(P)

for label,B in zip([int(v)+1 for v in bad]+["double block"],roots):
    base,cnt = rowdata(B)
    for budget in range(9):
        G = tryrow(B,base,cnt,gaps(24),budget)
        if G is not None:
            e = save(G)
            assert e==budget
            print("24-core",label,"exact minimum AP6 with no red K5 and no blue K6:",e,flush=True)
            break
    else:
        print("24-core",label,"minimum > 8 under both clique constraints",flush=True)
    if model is not None: break

# Heat-bath over near-misses without ANY blue K6. Unlike an AP-free
# core walk, deleting an arbitrary vertex may retain several APs.
# These inherited copies must be charged before solving the new row.
it = 0
while model is None and monotonic()<start+239:
    it+=1
    if not pool or rng.random()<.06:
        B = rng.choice(roots)
        kept = 0
    else:
        selected = rng.choices(list(pool.values()),k=5)
        G,P = min(selected,key=lambda t:len(t[1])) if rng.random()<.8 else selected[0]
        if len(P) and rng.random()<.85:
            freq = Counter(P.ravel().tolist())
            v = rng.choice([i for i,c in freq.items() if c==max(freq.values())])
        else: v = rng.randrange(25)
        B = delete(G,v)
        kept = sum(v not in T for T in P)
    base,cnt = rowdata(B)
    order = gaps(24)
    if not kept:
        G = tryrow(B,base,cnt,order,0)
        if G is not None:
            save(G)
            break
    target = (max(1,min(9,best))+rng.choices([0,1,2,4,7],weights=[7,5,4,2,1])[0])
    if kept<=target:
        G = tryrow(B,base,cnt,order[:rng.randrange(4,17)],target-kept)
        if G is not None:
            assert save(G)<=target

print("K6-free near-miss walk",it,"pool energy histogram",dict(Counter(len(P) for G,P in pool.values())),
      "row gap decisions",sum(stats.values()),"seconds",round(monotonic()-start,1),flush=True)

if model is not None:
    assert direct(model)==(0,0,0)
    n = 26
    base,cnt = rowdata(model)
    G = tryrow(model,base,cnt,gaps(25),0)
    if G is not None:
        assert direct(G)==(0,0,0)
    else:
        E = {p:v for v,p in enumerate(combinations(range(n),2),1)}
        C = [[E[p] for p in combinations(T,2)] for T in combinations(range(n),5)]
        L = R = E
        top = len(E)
        for k in range(3,7):
            U,W = {},{}
            for (i,j),b in E.items():
                if j-i+1<k: continue
                for D,T in ((U,[R[h,j] for h in range(i+1,j) if (h,j) in R]),
                            (W,[L[i,h] for h in range(i+1,j) if (i,h) in L])):
                    top+=1
                    D[i,j]=top
                    C.extend(([-top,b],[-top,*T]))
                    C.extend([top,-b,-x] for x in T)
            L,R=U,W
        C.extend([-v] for v in L.values())
        with Solver(name="g4",bootstrap_with=C,with_proof=True) as s:
            s.set_phases([v if j<25 and model[i,j] else -v for (i,j),v in E.items()])
            ans = None
            while ans is None and monotonic()<start+280:
                s.conf_budget(18000)
                ans=s.solve_limited()
            print("26 unrestricted",ans,"UNSAT would require independent replay",flush=True)
            if ans is True:
                pos = set(s.get_model())
                m = sum(1<<(v-1) for v in E.values() if v not in pos)
                assert direct(graph(26,m))==(0,0,0)
```
