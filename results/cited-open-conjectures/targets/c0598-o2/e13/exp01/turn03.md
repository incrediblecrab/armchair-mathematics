```python
from pathlib import Path
import runpy, json, time
from collections import Counter

game_src = r'''
from itertools import combinations, combinations_with_replacement, permutations
from functools import lru_cache
import numpy as np

def bits(m):
    while m:
        t=m & -m
        yield t.bit_length()-1
        m-=t

def rowspace(A):
    # A P6 using one new vertex leaves P5, P4+P1, or P3+P2 on deletion.
    n=len(A)
    extent=1<<(1<<n)
    universe=extent-1
    cols=[(universe//((1<<(1<<j))+1))<<(1<<j) for j in range(n)]
    rows=universe & ~cols[3] & ~1
    for j in range(n):
        if A[j].bit_count()==10: rows &= ~cols[j]
    for m in range(1<<n):
        if m.bit_count()>10: rows &= ~(1<<m)
    before=rows.bit_count()
    forb=[]
    for T in combinations(range(n),5):
        S=sum(1<<j for j in T)
        N={j:A[j]&S for j in T}
        counts=sorted(h.bit_count() for h in N.values())
        ends=[j for j in T if N[j].bit_count()==1]
        if counts==[1,1,2,2,2] or counts==[0,1,1,2,2]:
            # In particular, do not confuse C3+P2 with P5.
            reachable=1<<ends[0]
            for _ in range(4):
                reachable |= sum(0 for _ in ()) | __import__('functools').reduce(
                    int.__or__, (N[j] for j in bits(reachable)),0)
            isolated=S & ~reachable
            if isolated.bit_count() != counts.count(0): continue
            targets=[isolated | (1<<j) for j in ends]
        elif counts==[1,1,1,1,2]:
            mid=next(j for j in T if N[j].bit_count()==2)
            targets=[(1<<a)|(1<<b) for a in bits(N[mid]) for b in bits(S&~(N[mid]|(1<<mid)))]
        else: continue
        for t in targets:
            f=universe
            for j in T: f &= cols[j] if t>>j&1 else ~cols[j]
            rows &= ~f
            forb.append((S,t))
    return cols,rows,before,forb

class Game:
    def __init__(self,A):
        self.A=A
        self.n=n=len(A)
        self.C=C=list(combinations_with_replacement(range(n),3))
        self.ix={c:k for k,c in enumerate(C)}
        self.root=self.ix[0,1,2]
        self.full=(1<<n)-1
        self.N=N=[a|1<<j for j,a in enumerate(A)]
        self.L=[list(bits(m)) for m in N]
        self.safe=np.array([self.full & ~(N[a]|N[b]|N[c]) for a,b,c in C],dtype=np.uint32)
        self.expand=idx=np.empty((n,n,n),dtype=np.int32)
        for k,c in enumerate(C):
            for d in set(permutations(c)): idx[d]=k
        self.indices=tuple(np.array(z) for z in zip(*C))
        self.nei=nei=np.zeros(1<<n,dtype=np.uint32)
        for m in range(1,1<<n):
            t=m&-m
            nei[m]=int(nei[m-t])|N[t.bit_length()-1]
        self.cols,self.rows,self.before,self.forb=rowspace(A)
    def exits(self,rows):
        ex=[]
        for a,b,c in self.C:
            avail=rows & ~(self.cols[a]|self.cols[b]|self.cols[c])
            ex.append(sum(1<<j for j,col in enumerate(self.cols) if col & avail))
        return np.array(ex,dtype=np.uint32)
    def fixed(self,rows,stop_on_loss=False):
        ex=self.exits(rows)
        W=self.safe.copy()
        hist=[W]
        while True:
            T=(self.nei[W] | ex)[self.expand]
            for axis in range(3):
                T=T.swapaxes(0,axis)
                T=np.stack([np.bitwise_and.reduce(T[L],axis=0) for L in self.L]).swapaxes(0,axis)
            V=self.safe & T[self.indices]
            if np.array_equal(V,W): break
            assert np.all((V&W)==V)
            W=V
            hist.append(W)
            if stop_on_loss and not (int(W[self.root]) & 8): break
        return bool(int(W[self.root])&8), hist
'''
game_src=game_src.replace("sum(0 for _ in ()) | __import__('functools').reduce(", "__import__('functools').reduce(")
Path("d10_game.py").write_text(game_src)
G=runpy.run_path("d10_game.py")
recordf=Path("d10_first_survey.json")
print("Existing survey and SAT generator:",recordf.is_file(),Path("d10_patch_search.py").is_file(),flush=True)
records=(json.loads(recordf.read_text()) if recordf.is_file() else
         [[[2,2,2,0],[770,197,50,1008,12,12,10,10,9,9],0,0]])
out=[]
start=time.monotonic()
for sig,A,*_ in records:
    if A is None: continue
    g=G["Game"](A)
    ok,h=g.fixed(g.rows,True)
    out.append([sig,A,g.rows.bit_count(),ok,len(h)-1])
    if len(out)==1 and Path("d10_patch_search.py").is_file():
        pf=runpy.run_path("d10_patch_search.py")["paths6"]
        direct=[]
        for m in range(1,1<<len(A)):
            if (m&8 or m.bit_count()>10 or
                any(A[i].bit_count()==10 for i in G["bits"](m))): continue
            if not pf([a|(((m>>i)&1)<<len(A)) for i,a in enumerate(A)]+[m],1):
                direct.append(m)
        assert direct==list(G["bits"](g.rows))
    if time.monotonic()-start>225: break
Path("d10_game_survey.json").write_text(json.dumps(out))
print("Single-row relaxation, first patch per SAT signature; (degree,survives,loss round or fixed round):",
      sorted(Counter((sum(s),ok,k) for s,A,n,ok,k in out).items()))
print("Compatible row count range:",min(x[2] for x in out),max(x[2] for x in out))
print("First local survivor:",next((x for x in out if x[3]),None))
print("Seconds:",round(time.monotonic()-start,2))
```
