```python
import ctypes.util, importlib.util, shutil, tempfile
from pathlib import Path

work = Path(tempfile.mkdtemp(prefix="lookup_g2_"))
print("work:", work)
print("modules:", {s: importlib.util.find_spec(s) is not None
                   for s in ("islpy", "z3", "ppl", "pysmt", "cvc5", "dd", "pysat")})
print("libraries:", {s: ctypes.util.find_library(s) for s in ("isl", "z3", "ppl", "bdd")})
print("executables:", {s: shutil.which(s) for s in ("z3", "isl", "mona", "cvc5", "g++")})

src = '''
from functools import lru_cache

# Coordinates are evaluations of the two simple roots. An element is (M,t).
E = (1,0,0,1,0,0)
S = ((1,0,-3,-1,0,1), (-1,0,3,1,0,0), (1,1,0,-1,0,0))
roots = ((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
coroots = ((2,-3),(-1,2),(-1,3),(1,0),(1,-1),(0,1))
def mul(g,h):
    a,b,c,d,p,q = g
    A,B,C,D,P,Q = h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def elem(word):
    g=E
    for s in word: g=mul(g,S[int(s)])
    return g
def point(g):
    a,b,c,d,p,q=g
    return a+b+12*p,c+d+12*q
@lru_cache(None)
def length(g):
    X,Y=point(g)
    return sum(abs((a*X+b*Y)//12) for a,b in roots)
def interval(word):
    I={E}
    for s in word:
        I |= {mul(g,S[int(s)]) for g in I}
    assert length(elem(word))==len(word)
    return I
def refl(i,k):
    a,b=roots[i]; p,q=coroots[i]
    return (1-p*a,-p*b,-q*a,1-q*b,k*p,k*q)
def raydegrees(I):
    # For each orientation M and line parallel to a coroot v, index its
    # translations by the primitive transverse form det(v,t).
    from collections import defaultdict
    lines=[defaultdict(list) for _ in roots]
    for g in I:
        for i,(p,q) in enumerate(coroots):
            lines[i][(g[:4],p*g[5]-q*g[4])].append(g)
    def rays(g):
        for i,(p,q) in enumerate(coroots):
            h=mul(refl(i,0),g)
            dest=lines[i].get((h[:4],p*h[5]-q*h[4]),())
            pos=[]; neg=[]
            for z in dest:
                k=(z[4]-h[4])//p if p else (z[5]-h[5])//q
                assert mul(refl(i,k),g)==z
                X,Y=point(z); a,b=roots[i]
                (pos if a*X+b*Y>0 else neg).append(k)
            for ks in (neg,pos):
                if ks: assert max(ks)-min(ks)+1==len(ks)
            yield i,neg,pos,dest
    return rays
'''
(work/"g2base.py").write_text(src)
exec(src)
w = "01212"*9+"1"
x = elem("212"+"012"*11)
I = interval(w)
rays = raydegrees(I)
def degree(g): return sum(len(d) for _,_,_,d in rays(g))
def seg(K): return (min(K),max(K)) if K else None
print("near miss:", elem(w), x, len(I), length(elem(w)), length(x))
for i,n,p,d in rays(x):
    print("root",roots[i],"negative/positive image k ranges",seg(n),seg(p))
print("degree",degree(x),"upward (rise,root,k,degree):",
      sorted((length(z)-length(x),roots[i],k,degree(z))
             for i,n,p,_ in rays(x) for k in n+p
             if length(z:=mul(refl(i,k),x))>length(x)))
```
