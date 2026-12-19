```python
from pathlib import Path
import sys, subprocess
w=next(Path(".").glob("twoarc_*/strip.py")).parent
(w/"coarse.py").write_text(r'''
from strip import *
from functools import reduce, lru_cache
import operator
D=tuple(fold(1<<j for j,(v,t,c,d) in enumerate(S) if u==v and r==t and not(c&~a or d&~b)) for u,r,a,b in S)
Z=(0,)*N
def meet(T,U): return tuple(x&y for x,y in zip(T,U))
def diag(T):return sum(x>>i&1 for i,x in enumerate(T))
def card(T):return sum(x.bit_count() for x in T)
def fixed():
    # Intersection over plain annular strips by truncated core and rim progress.
    # Compose with a common suffix table, obtaining a sound lower bound.
    all1=tuple([(1<<N)-1]*N)
    base=pre(CS,D)
    M={(c,k):all1 for c in range(1,5) for k in range(5)}
    M[1,0]=base
    while True:
        Q=dict(M)
        for (c,k),T in M.items():
            for dest,U in [((min(c+1,4),k),pre(CS,T)),((c,min(k+1,4)),pre(RS,T))]:
                Q[dest]=meet(Q[dest],U)
        if Q==M:break
        M=Q
    return M
if __name__=="__main__":
    M=fixed()
    for c in range(1,5):
        print("plain-prefix common, core",c,[(card(M[c,k]),diag(M[c,k])) for k in range(5)])
    # Exact common intersections of downward word tables via antichains
    import strip
    strip.I=D
    L=minima()
    for k,Y in enumerate(L):
        T=reduce(meet,(t for t,w in Y.values()))
        print("down-closed words, rim",k,"minima",len(Y),"intersection size/diag",card(T),diag(T),
              "minima word samples",[v[1] for v in list(Y.values())[:6]])
''')
subprocess.run([sys.executable,str(w/"coarse.py")],check=True)
```
