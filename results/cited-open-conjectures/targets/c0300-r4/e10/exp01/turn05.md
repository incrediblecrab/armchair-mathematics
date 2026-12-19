```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement, product
from pathlib import Path
from time import monotonic
import json
import networkx as nx

start = monotonic()
def bits(m):
    while m:
        z = m & -m
        yield z.bit_length()-1
        m ^= z

def graph(A):
    G = nx.empty_graph(len(A))
    G.add_edges_from((i,j) for i,x in enumerate(A) for j in bits(x) if i<j)
    return G

def rows(G):
    return tuple(sum(1<<j for j in G[i]) for i in range(len(G)))

def oracle(A):
    @lru_cache(None)
    def f(m):
        if not m: return 0
        z=m&-m
        return max(f(m^z),1+f((m^z)&~A[z.bit_length()-1]))
    return f

def union(parts):
    A=[]
    for H in parts:
        off=len(A)
        A.extend(x<<off for x in H)
    return tuple(A)

directory=Path("sixset-1esi60cl")
names=("disconnected","connected")
if all((directory/(name+".json")).is_file() for name in names):
    catalogs=[(name,json.loads((directory/(name+".json")).read_text())) for name in names]
else:
    # Self-contained fallback if the runner has reset its working directory.
    # This exhausts disconnected profiles with largest component at most 8.
    catalog={}
    for G in nx.graph_atlas_g():
        if not len(G) or not nx.is_connected(G) or max(dict(G.degree()).values())>3:
            continue
        if any(nx.triangles(G).values()) or not nx.check_planarity(G)[0]: continue
        A=rows(G)
        catalog.setdefault((len(A),oracle(A)((1<<len(A))-1)),[]).append(A)
    G=nx.cycle_graph(4)
    G.add_edges_from([(0,4),(4,5),(5,2),(1,6),(6,7),(7,3)])
    catalog[8,3]=[rows(G)]
    cases=[]
    for sizes in [(2,2,8,8),(2,5,5,8),(4,8,8),(5,5,5,5),(5,7,8)]:
        for P in product(*(catalog[n,(3*n+7)//8] for n in sizes)):
            if all(len(x)!=len(y) or x<=y for x,y in zip(P,P[1:])):
                cases.append(union(P))
    catalogs=[("disconnected-max8",cases)]
    print("Catalog files not present: using the independently reconstructed profiles.",flush=True)

def screen(A):
    # Choose T to contain one endpoint of every edge of the matching G[S].
    # Of the three other members of S, m are leaves (one per marked claw);
    # the remaining 3-m form D in the core. Every vertex of D has core
    # degree three: an edge to a claw leaf would give distance two to T.
    # Distinct vertices of D are at distance at least three.
    A=tuple(A)
    n=len(A)
    full=(1<<n)-1
    f=oracle(A)
    assert n==20 and f(full)==8
    cubic=sum(1<<i for i,x in enumerate(A) if x.bit_count()==3)
    ports=full^cubic
    cap2=sum(1<<i for i,x in enumerate(A) if x.bit_count()<=1)
    cap3=sum(1<<i for i,x in enumerate(A) if not x)
    closed=[x|(1<<i) for i,x in enumerate(A)]
    ds=[[] for _ in range(4)]
    for k in range(4):
        for D in combinations(bits(cubic),k):
            if all(not closed[i]&closed[j] for i,j in combinations(D,2)):
                ds[k].append(sum(1<<i for i in D))

    # For claw i let U be its union of core neighbors. Selecting its three
    # leaves and the opposite two centers gives a 5-set. Hence alpha(A-U)
    # <= 7. If this claw is marked, a surviving 7-set would give a 12-set
    # with three members of S. Even for an unmarked claw, NO surviving
    # 7-set may contain a vertex of D.
    doubles=[]
    records=[]
    for k in range(1,min(6,ports.bit_count())+1):
        for P in combinations(bits(ports),k):
            U=sum(1<<i for i in P)
            if any(z&U==z for z in doubles): continue
            rem=full^U
            a=f(rem)
            if a>7: continue
            if a<=6:
                doubles.append(U)
            else:
                safe=sum(1<<i for i in bits(cubic) if f(rem & ~closed[i])<=5)
                if safe: records.append((U,safe))
    f.cache_clear()

    # Contract the three claws, keeping just the indicated core links.
    # Minimal union masks suffice at this stage because both the capacity
    # and the minor-planarity tests are downward closed.
    G=graph(A)
    @lru_cache(None)
    def planar(links):
        H=G.copy()
        for r,U in enumerate(links,n):
            H.add_edges_from((r,i) for i in bits(U))
        return nx.check_planarity(H)[0]
    def individually(U):
        return U.bit_count()<=1 or planar((U,))
    doubles=tuple(U for U in doubles if individually(U))
    records=[(U,s) for U,s in records if individually(U)]
    @lru_cache(None)
    def minimal(D):
        keep=[]
        for U in sorted(set(doubles)|{x for x,s in records if D&s==D},
                        key=lambda x:(x.bit_count(),x)):
            if not any(z&U==z for z in keep):
                keep.append(U)
        return tuple(keep)
    @lru_cache(None)
    def allocation(m,F):
        fam=(doubles,)*m+(F,)*(3-m)
        def search(r,one,two,chosen):
            if r==3:
                return planar(tuple(sorted(chosen)))
            for U in fam[r]:
                if r and fam[r]==fam[r-1] and U<chosen[-1]: continue
                if U&one&~cap2 or U&two&~cap3: continue
                cand=chosen+(U,)
                if r==1 and not planar(tuple(sorted(cand))): continue
                if search(r+1,one|U,two|(one&U),cand): return True
            return False
        return search(0,0,0,())
    out={}
    for m in range(4):
        if m and not doubles: continue
        ans=[]
        for D in ds[3-m]:
            F=() if m==3 else minimal(D)
            if allocation(m,F): ans.append(D)
        if ans: out[m]=ans
    planar.cache_clear()
    return out

for name,cores in catalogs:
    hist=Counter()
    marked=Counter()
    surv=[]
    done=0
    for A in cores:
        if monotonic()-start>267: break
        res=screen(A)
        done+=1
        hist[tuple(res)]+=1
        for m,D in res.items(): marked[m]+=len(D)
        if res: surv.append([A,res])
    print("branch",name,"examined",done,"of",len(cores),
          "profile -> cores",sorted(hist.items()),
          "(m -> surviving choices of D)",dict(sorted(marked.items())),
          "elapsed",round(monotonic()-start,1),flush=True)
    if directory.is_dir():
        (directory/(name+"-union-screen.json")).write_text(json.dumps(
            {"complete":done==len(cores),"examined":done,"survivors":surv},
            separators=(",",":")))
    if surv:
        A,res=surv[0]
        print("first remaining core",nx.to_graph6_bytes(graph(A),header=False).strip().decode(),
              "first D mask per m",{m:hex(ds[0]) for m,ds in res.items()},flush=True)
```
