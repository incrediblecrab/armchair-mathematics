```python
from pathlib import Path
import tempfile, shutil, importlib.util
from collections import Counter
import networkx as nx

print("Local census inputs:", [str(p) for pat in ("*.g6","*.g6.gz","*.s6","*core*.pkl","*census*.py") for p in Path.cwd().glob(pat) if p.is_file()][:80])
print("Available tools:", {s:shutil.which(s) for s in ("geng","nauty-geng","labelg","nauty-labelg","g++","clang++")})
print("Graph packages:", {s:bool(importlib.util.find_spec(s)) for s in ("pynauty","igraph","rustworkx","numba","pysat")})
work = Path(tempfile.mkdtemp(prefix="exit24-", dir="."))
print("Experiment directory:", work, flush=True)
src = r'''
from itertools import combinations_with_replacement, product
from functools import lru_cache
import numpy as np
import networkx as nx

def ids(s):
    while s:
        b=s&-s
        yield b.bit_length()-1
        s-=b

def bits(g):
    return tuple(sum(1<<j for j in g[i]) for i in range(len(g)))

def comps(A,s):
    while s:
        f=s&-s; q=0
        while f:
            q|=f
            n=0
            for i in ids(f): n|=A[i]
            f=n&s&~q
        yield q
        s^=q

def add(A,s):
    n=len(A)
    return tuple(a|(((s>>i)&1)<<n) for i,a in enumerate(A))+(s,)

def graph(A,masks,edges=()):
    h=len(A)
    B=A+(0,)
    for j,x in enumerate(masks):
        s=x|(1<<h)
        for k in range(j):
            if (k,j) in edges: s|=1<<(h+1+k)
        B=add(B,s)
    return B

def haspath(A,k):
    allv=(1<<len(A))-1
    def search(i,avail,left):
        nxt=A[i]&avail
        if left==1: return bool(nxt)
        rest=avail&~A[i]
        return any(search(j,rest,left-1) for j in ids(nxt))
    return any(search(i,allv^(1<<i),k-1) for i in range(len(A)))

def game(A,t,region=None):
    n=len(A); U=(1<<n)-1
    if region is None: region=U
    N=tuple(a|(1<<i) for i,a in enumerate(A))
    cop=list(combinations_with_replacement(range(n),t))
    pos={c:i for i,c in enumerate(cop)}
    def covered(c):
        m=0
        for i in c: m|=N[i]
        return m
    safe=np.array([region&~covered(c) for c in cop],dtype=np.uint32)
    if not safe.all(): return 0,len(cop),0
    nb=[tuple(ids(s)) for s in N]
    off=[]; mov=[]
    for c in cop:
        off.append(len(mov))
        mov.extend({pos[tuple(sorted(p))] for p in product(*(nb[i] for i in c))})
    off=np.array(off); mov=np.array(mov)
    def lift(s):
        m=s
        for i in ids(s): m|=A[i]
        return m
    S=safe.copy()
    while True:
        u,inv=np.unique(S,return_inverse=True)
        reach=np.array([lift(int(s)) for s in u],dtype=np.uint32)[inv]
        T=S&np.bitwise_and.reduceat(reach[mov],off)
        if not T.all(): return 0,len(cop),0
        if np.array_equal(T,S): return sum(int(s).bit_count() for s in T),len(cop),int(np.count_nonzero(T))
        S=T

def masks(A,d):
    h=len(A); U=(1<<h)-1
    avail=sum(1<<i for i in range(h) if A[i].bit_count()<d)
    tests=[set() for _ in A]
    for i in ids(avail):
        for j in ids(A[i]):
            for k in ids(A[j]&~(A[i]|1<<i)):
                for l in ids(A[k]&~(A[j]|A[i]|1<<i|1<<j)):
                    tests[i].add((1<<j)|(1<<k)|(1<<l))
    stats=[0]*4; out=[]
    x=avail
    while x:
        if x.bit_count()<d:
            stats[0]+=1
            if all(x&p for i in ids(x) for p in tests[i]):
                stats[1]+=1; B=graph(A,[x])
                if not haspath(B,6):
                    stats[2]+=1
                    if game(B,2,U)[0]:
                        stats[3]+=1; out.append(x)
        x=(x-1)&avail
    return stats,sorted(out)

def pairtable(A,d,M):
    out={}
    for x,y in combinations_with_replacement(M,2):
        for e in (0,1):
            B=graph(A,[x,y],[(0,1)] if e else [])
            if max(a.bit_count() for a in B)<=d and not haspath(B,6):
                out[x,y]=out.get((x,y),0)|(1<<e)
    return out

def exit_test(A,d,M,pairs):
    h=len(A); U=(1<<h)-1
    def off(x,y): return pairs.get(tuple(sorted((x,y))),0)&1
    def fits(x,y,z):
        return all(A[j].bit_count()+((x>>j)&1)+((y>>j)&1)+((z>>j)&1)<=d for j in ids(x|y|z))
    keep=[]; witness={}
    for x in M:
        pool=[y for y in M if off(x,y)]
        for C in comps(A,U^x):
            for i in ids(x):
                if not A[i]&C: continue
                found=False
                for Q in comps(A,C&~A[i]):
                    E=[y for y in pool if not y&(1<<i) and y&Q]
                    for y,z in combinations_with_replacement(E,2):
                        if off(y,z) and fits(x,y,z):
                            found=True
                            witness[x,C,i,Q]=(y,z)
                            break
                    if found: break
                if not found: break
            else:
                keep.append(x); break
    return keep,witness
'''
(work/"exitlib.py").write_text(src)
exec(src)
for g6 in ("M@Q?wxdXdQtSsTsi?", "M??HiidpbpvIugyo?"):
    A=bits(nx.from_graph6_bytes(g6.encode()))
    for d in (7,9):
        counts,M=masks(A,d)
        P=pairtable(A,d,M)
        K,W=exit_test(A,d,M,P)
        print(g6,"d",d,"masks/legal,endpoint,P6free,resistant",counts,
              "compatible pair types",len(P),"allow nonedge",sum(bool(v&1) for v in P.values()),
              "two-exit survivors",K,"witness records",len(W),flush=True)
        if d==7: print("split-core resistant masks",M,flush=True)
```
