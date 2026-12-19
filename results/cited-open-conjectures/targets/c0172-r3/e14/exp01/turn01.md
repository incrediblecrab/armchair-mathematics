```python
from pathlib import Path
import tempfile, shutil, sys, os
w = Path(tempfile.mkdtemp(prefix="twoarc_", dir="."))
print("workspace", w, "compiler", shutil.which("g++"), "python", sys.version.split()[0])
(w/"strip.py").write_text(r'''
from itertools import permutations
from collections import deque, Counter
FULL=15
def sat(m): return FULL if m.bit_count()>=3 else m
S=[(u,r,a,b) for u in range(4) for r in range(4)
   for a in range(16) if a>>r&1 and sat(a)==a
   for b in range(16) if b>>u&1 and sat(b)==b]
idx={s:i for i,s in enumerate(S)}
N=len(S)
def step(s,core):
    u,r,a,b=s
    if not core:
        for x,y,c,d in step((r,u,b,a),True): yield y,x,d,c
        return
    for t in range(4):
        if sat(a|1<<t)==FULL:
            yield t,r,(1<<u)|(1<<r),sat(b|1<<t)
CS,RS=[[[idx[t] for t in step(s,core)] for s in S] for core in (True,False)]
I=tuple(1<<j for j in range(N))
def pre(trans,T):
    return tuple(fold(T[j] for j in l) for l in trans)
def fold(it):
    v=0
    for a in it:v|=a
    return v
rep=set(range(N))
for p in permutations(range(4)):
    m=[sum(1<<p[j] for j in range(4) if x>>j&1) for x in range(16)]
    rep={i for i in rep if idx[(p[S[i][0]],p[S[i][1]],m[S[i][2]],m[S[i][3]])]>=i}
rep=sorted(rep)
def key(T):return tuple(T[i] for i in rep)
def leq(a,b):return all(x&~y==0 for x,y in zip(a,b))
def minima():
    # Words start with any fixed core edge, and may be prefixed by either step.
    # Thus every word ends at a core advance; rim runs occur before their core edge.
    M=[{} for _ in range(5)]
    def add(T,w,k):
        a=key(T)
        if any(leq(b,a) for b in M[k]):return
        for b in [b for b in M[k] if leq(a,b)]: del M[k][b]
        M[k][a]=(T,w)
        Q.append((a,w,k))
    Q=deque()
    add(pre(CS,I),"C",0)
    while Q:
        a,w,k=Q.popleft()
        if a not in M[k]:continue
        T=M[k][a][0]
        add(pre(CS,T),"C"+w,k)
        add(pre(RS,T),"R"+w,min(4,k+1))
    return M
if __name__=="__main__":
    M=minima()
    print("states and representative rows",N,len(rep))
    for k,D in enumerate(M):
        diag=[sum(bool(row>>i&1) for i,row in enumerate(t)) for t,w in D.values()]
        print("progress",k,"minimal strip tables",len(D),"word lengths",
              (min(len(w) for t,w in D.values()),max(len(w) for t,w in D.values())),
              "diagonal range",(min(diag),max(diag)))
''')
import subprocess
subprocess.run([sys.executable,str(w/"strip.py")],check=True)
```
