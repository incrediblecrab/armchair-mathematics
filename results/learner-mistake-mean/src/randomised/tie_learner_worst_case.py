from fractions import Fraction as F
from functools import lru_cache
H=F(1,2)
P=[None,F(0)]
for c in range(2,80):
    best=F(0)
    for j in range(1,c):
        if 2*j>c: v=max(P[j],1+P[c-j])
        elif 2*j<c: v=max(P[c-j],1+P[j])
        else: v=H+P[j]
        best=max(best,v)
    P.append(best)
lam=lambda x: x.bit_length()-1
@lru_cache(None)
def L(g):  # Ldim of version space before first positive: empty + intervals inside gaps (sorted tuple)
    # |H| = 1 + sum g(g+1)/2 ; Ldim>=d+1 iff exists x with both branches >= d
    if sum(g)==0: return 0
    best=0
    for idx,G in enumerate(g):
        rest=g[:idx]+g[idx+1:]
        for i in range(1,G+1):
            pos=lam(i)+lam(G-i+1)   # after positive at position i of gap G
            neg=L(tuple(sorted([t for t in rest+(i-1,G-i) if t>0])))
            best=max(best,1+min(pos,neg))
    return best
for m in range(1,31):
    W=max(1+P[cl]+P[m+1-cl] for cl in range(1,m+1))
    ld=L((m,))
    print(m,"Ldim",ld,"W",W,"ok" if W<=ld else "FAIL")
