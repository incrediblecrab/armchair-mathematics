```python
from collections import Counter
import ctypes.util

E=(1,0,0,1,0,0)
S=((1,0,-3,-1,0,1),(-1,0,3,1,0,0),(1,1,0,-1,0,0))
roots=((1,0),(0,1),(1,1),(2,1),(3,1),(3,2))
def mul(g,h):
    a,b,c,d,p,q=g; A,B,C,D,P,Q=h
    return (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D+0 if False else c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q) if False else (a*A+b*C,a*B+b*D,c*A+d*C,c*B+d*D,a*P+b*Q+p,c*P+d*Q+q)
def length(g):
    a,b,c,d,p,q=g; X=a+b+12*p; Y=c+d+12*q
    return sum(abs((i*X+j*Y)//12) for i,j in roots)
def tr(p,q): return (1,0,0,1,p,q)
def reduced(g):
    word=[]
    while g!=E:
        for i,s in enumerate(S):
            h=mul(s,g)
            if length(h)<length(g):
                g=h; word.append(i); break
        else: raise AssertionError(g)
    return word
def extend(I,word):
    for i in word: I=I|{mul(g,S[i]) for g in I}
    return I
F=[E]
for f in F:
    for s in S[1:]:
        h=mul(f,s)
        if h not in F: F.append(h)
assert len(F)==12
for A,B in [(1,0),(0,1)]:
    word=reduced(tr(A,B))
    V={(a*A+b*B,c*A+d*B) for a,b,c,d,_,_ in F}
    print("fundamental",A,B,"word",word,"orbit",sorted(V))
    I={E}
    for n in range(25):
        N=extend(I,word)
        # When equality holds ONCE, it holds forever: extend() commutes
        # with unions and left translations. Weyl-invariance also lets
        # the union of orbit translations pass any finite prefix.
        M={(a,b,c,d,p+u,q+v) for a,b,c,d,p,q in I for u,v in V}
        print(n,len(I),len(N),len(N-M),len(M-N),flush=True)
        if N==M:
            print("certified unbounded orbit-sum recurrence from",n)
            break
        if n in [5,15]:
            print("miss/extra sample",sorted(N-M)[:2],sorted(M-N)[:2])
        I=N
print("solver libraries",ctypes.util.find_library("isl"),ctypes.util.find_library("z3"))
```
