```python
from itertools import combinations
from collections import Counter
import sympy as sp

E=255
p=[1<<i for i in range(8)]
pairs=[p[i]|p[i+4] for i in range(4)]
A,B,C=pairs[0],pairs[2],pairs[3]
def sub(x,y): return not x&~y
def lab(x): return ''.join(str(i+1) for i in range(8) if p[i]&x)
L=[x|y for x,y in combinations(p,2)]
Q={x|y for x,y in combinations(pairs,2)}-{A|B}
H=sorted(Q|{x|y|z for x,y,z in combinations(p,3) if not any(sub(x|y|z,t) for t in Q)})
F=[0]+p+L+H+[E]
heavy={p[0]|p[7],p[3]|p[4],C}
hi={s:2 if s in H or s in heavy or s==E else int(s in L and s not in (A,B)) for s in F}
lo={s:2 if s==E or any(sub(t,s) for t in heavy) else 0 for s in F}
for s in H:
    if (sub(A,s) or sub(B,s)) and not lo[s]: hi[s]=1

def packs(sets,used=0,j=0):
    yield ()
    for i in range(j,len(sets)):
        s,d=sets[i]
        if not d&used:
            for t in packs(sets,used|d,i+1): yield (s,)+t

ineq=[]
for U,G in combinations(F,2):
    if not sub(U,G): continue
    ss=[(s,s&~U) for s in L+H if U!=s!=G and sub(U,s) and sub(s,G)]
    for S in packs(ss):
        k=len(S)
        if not k: continue
        i,j=[int(sub(t,G))+(k-1)*int(sub(t,U))-sum(sub(t,s) for s in S) for t in (A,B)]
        if not j: ineq.append((U,G,S,2*i))
changed=True
while changed:
    changed=False
    for U,G,S,K in ineq:
        n=len(S)-1
        z=K+hi[G]+n*hi[U]-sum(lo[s] for s in S)
        if z<0:
            print("infeasible independent of v:",lab(U),lab(G),[lab(s) for s in S],z)
            raise SystemExit
        for s in S:
            if hi[s]>lo[s]+z: hi[s]=lo[s]+z; changed=True
        if lo[G]<hi[G]-z: lo[G]=hi[G]-z; changed=True
        if n and lo[U]<hi[U]-z//n: lo[U]=hi[U]-z//n; changed=True

print("remaining residual domains",Counter((lo[s],hi[s]) for s in L+H))
print("undetermined lines",[(lab(s),lo[s],hi[s]) for s in L if lo[s]!=hi[s]])
print("undetermined planes",[(lab(s),lo[s],hi[s]) for s in H if lo[s]!=hi[s]])
v=sp.Symbol("v")
def volume(h):
    t={s:h[s]+2*int(sub(A,s))+v*int(sub(B,s)) for s in F}
    z=t[E]**3-sum(t[s]**3 for s in H)
    for l in L:
        hs=[k for k in H if sub(l,k)]
        b=t[l]
        delta=t[E]+(len(hs)-1)*b-sum(t[k] for k in hs)
        z+=(len(hs)-1)*b**3-3*delta*b**2
    return sp.expand(z)
print("volume at componentwise lower residual heights",volume(lo))
print("volume at componentwise upper residual heights",volume(hi))
```
