```python
from pathlib import Path
from itertools import combinations_with_replacement
from collections import Counter
import sys, pickle, time, gc

work, = Path(".").glob("k4grid-*")
sys.path.insert(0,str(work))
import grid

two_src = r'''
from grid import Grid,bits
from functools import lru_cache

class Two:
    def __init__(self,A,B):
        g=self.g=Grid(A,B)
        self.r=g.idx[8,0,0]
        self.moves=[[i for i in bits(g.fixed[j]|(1<<j))] for j in range(3)]
        self.first=[i for i in self.moves[0]
                    if all(x<=1 for x in g.v[i][1:])]
        self.second={}
        for i in self.first:
            s,a,b=g.v[i]
            self.second[i]=[j for j in self.moves[1]
                            if g.v[j][1]<=max(1,a+1) and g.v[j][2]<=max(1,b+1)]
        self.third=g.fixed[2]|4

    def win(self,m):
        g=self.g
        N=g.adj(m)
        cl=[y|(1<<i) for i,y in enumerate(N)]
        target=cl[self.r]
        for i in self.first:
            rest=target & ~cl[i]
            for j in self.second[i]:
                opts=self.third
                need=rest & ~cl[j]
                while need and opts:
                    b=need&-need
                    opts &= cl[b.bit_length()-1]
                    need-=b
                if opts:
                    return (i,j,(opts&-opts).bit_length()-1)
        return None
'''
(work/"two.py").write_text(two_src)
from two import Two
started=time.monotonic()
grids=[(6,6)]+[p for p in combinations_with_replacement(range(1,7),2) if p!=(6,6)]
def get(A,B):
    return pickle.loads((work/f"state-{A}-{B}.pkl").read_bytes())
for A,B in grids:
    if time.monotonic()-started>120: break
    if not (work/f"state-{A}-{B}.pkl").exists():
        grid.search(A,B,work,65)
print("Beginning game checks", flush=True)
cache={}
for A,B in grids:
    if time.monotonic()-started>255 or not (work/f"state-{A}-{B}.pkl").exists(): break
    _,good,_,done=get(A,B)
    if not done: continue
    a,b=min(A,5),min(B,5)
    T=Two(a,b)
    loss=[]
    for m in sorted(good):
        key=(a,b,m)
        if key not in cache: cache[key]=T.win(m) is not None
        if not cache[key]: loss.append(m)
    (work/f"deep-{A}-{B}.pkl").write_bytes(pickle.dumps(loss))
    print((A,B),"gamma4:",len(good),"won within 2 cop turns from three distinct hubs:",
          len(good)-len(loss),"unresolved:",len(loss),"sample:",loss[:8],flush=True)
    grid.Grid.reps.cache_clear()
print("Seconds:",round(time.monotonic()-started,2),flush=True)
```
