```python
import pathlib, sys, time
from collections import Counter
work = pathlib.Path("/tmp/biclique23_zpjwg3n9")
sys.path.insert(0,str(work))
from core23 import *

src = r'''
from core23 import *
from itertools import combinations_with_replacement
from functools import reduce
from operator import or_, and_

p4 = tuple(combinations(range(4),2))
adjtab = {}
for path in permutations(range(6)):
    if path[0] > path[-1]:
        continue
    E = {tuple(sorted(ij)) for ij in zip(path,path[1:])}
    if (4,5) not in E:
        continue
    e = sum(1<<j for j,ij in enumerate(p4) if ij in E)
    a = sum(1<<i for i in range(4) if (i,4) in E)
    b = sum(1<<i for i in range(4) if (i,5) in E)
    adjtab.setdefault(e,{}).setdefault(a,set()).add(b)
assert sum(len(bs) for d in adjtab.values() for bs in d.values()) == 120

@lru_cache(maxsize=16384)
def ranges4(n,S):
    c = cols(n)
    v = [(1<<(1<<n))-1]
    for i in S:
        v = [a & ~c[i] for a in v] + [a & c[i] for a in v]
    return v

def type_adj(H,t):
    n = len(H)
    M = 1<<n
    adj = [t]*M
    for S in combinations(range(n),4):
        e = sum(1<<k for k,(i,j) in enumerate(p4) if H[S[i]] & (1<<S[j]))
        if e not in adjtab:
            continue
        rng = ranges4(n,S)
        for a,bs in adjtab[e].items():
            X = t & rng[a]
            if X:
                ban = reduce(or_,(rng[b] for b in bs),0)
                for m in bits(X):
                    adj[m] &= ~ban
    return adj

@lru_cache(maxsize=4)
def triples(n):
    cc = tuple(combinations_with_replacement(range(n),3))
    return cc,{C:i for i,C in enumerate(cc)}

class Game:
    def __init__(self,H,t,check=False):
        self.H,self.t = H,t
        n=len(H)
        self.n=n
        c=cols(n)
        adj=type_adj(H,t)
        if check:
            Y=list(bits(t))
            for m in Y[::max(1,len(Y)//15)]:
                tj=types(add(H,m),t)
                assert adj[m] == (tj >> (1<<n))
        self.allv = ((1<<n)-1)|(t<<n)
        self.N = N = [(v|(1<<i))|((t&c[i])<<n) for i,v in enumerate(H)]
        N.extend((m | (adj[m]<<n)) if (t >> m)&1 else 0 for m in range(1<<n))
        cc,ix=triples(n)
        self.cc,self.ix=cc,ix
        self.s = [self.allv & ~(N[i]|N[j]|N[k]) for i,j,k in cc]
        self.dests=[[ix[d] for d in moves(H,C)] for C in cc]

    def dilation(self,x):
        y=0
        for i in bits(x):
            y |= self.N[i]
            if y == self.allv:
                break
        return y

    def solve(self):
        T=self.s
        sizes=[sum(x.bit_count() for x in T)]
        while sizes[-1]:
            cache={x:self.dilation(x) for x in set(T)}
            prev=[cache[x] for x in T]
            nex=[]
            for x,ds in zip(T,self.dests):
                for i in ds:
                    x &= prev[i]
                    if not x:
                        break
                nex.append(x)
            sizes.append(sum(x.bit_count() for x in nex))
            T=nex
            if sizes[-1]==sizes[-2]:
                break
        return T,sizes

def solve(H,t,check=False):
    G=Game(H,t,check)
    T,sizes=G.solve()
    return T[G.ix[B]],sizes
'''
(work/"game23.py").write_text(src)
from game23 import *
ss=list(seeds())
tot=Counter()
bs={}
saved=[]
start=time.monotonic()
for s,p,w,H in ss:
    if time.monotonic()-start>235:
        break
    t=types(H)
    root,sizes=solve(H,t,check=not saved)
    saved.append((s,p,w,root,sizes))
    d=bs.setdefault(s,Counter())
    d["seeds"]+=1
    d["survive"]+=bool(root)
    d["named"]+=(root&1023).bit_count()
    d["fresh"]+=(root>>10).bit_count()
    tot["type_count"]+=t.bit_count()
    tot["nonempty_fixed_seed"]+=bool(sizes[-1])
    tot["seed_reps"]+=1
import pickle
(work/"seedfp.pkl").write_bytes(pickle.dumps(saved))
print("type game: named cops; exact single-type and adjacent-pair P6 compatibility; passing allowed")
print(dict(tot))
print("shore : processed seeds, nonempty B openings, named/fresh states surviving fixed point")
for s,d in sorted(bs.items()):
    print(s,*(d[k] for k in ("seeds","survive","named","fresh")))
print("iteration counts (including last equality test if nonempty):", sorted(Counter(len(x[-1])-1 for x in saved).items()))
print("first five surviving seeds (s,p,orbit,named/fresh,total states per round):")
for s,p,w,r,h in [v for v in saved if v[3]][:5]:
    print(s,p,w,(r&1023).bit_count(),(r>>10).bit_count(),h)
print("cutoff seeds:",len(ss)-len(saved),"seconds:",round(time.monotonic()-start,2))
```
