```python
from math import comb, isqrt
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Compress the adaptive certificate into a short menu of rational separators.
# Rebuild the finite block matrices without any saved files.
L = 6
S = [(a,b,c) for a in range(L+1) for b in range(L-a+1) for c in range(L-a-b+1)]
I = {s:i for i,s in enumerate(S)}
X = [(k,h,j) for k in range(L+1) for h in range(L-k+1) for j in range(2*h+1)]
IX = {s:i for i,s in enumerate(X)}
expand = np.zeros((len(S),len(X)),dtype=object)
for i,(a,b,c) in enumerate(S):
    for k in range(a+1):
        for j in range(b+1):
            expand[i,IX[k,b+c,2*j+c]] = (-1)**(a-k)*comb(a,k)*comb(b,j)

@cache
def column(B,h):
    return comb(B+h,h), comb(B+h-1,h-1) if h else 0

def matrix(r):
    raw = np.zeros((len(X),len(S)),dtype=object)
    for i,(k,h,j) in enumerate(X):
        for H in range(h,L+1):
            K = k+r+2*(h-H)
            if K<0: continue
            d,x = column(K,H-h)
            for J in range(H+1):
                u,v = j+r-J, 2*h-j+r-2*H+J
                if min(u,v)<0 or (u|v)&1: continue
                f,y = column(J,u//2)
                g,z = column(2*H-J,v//2)
                t = d*f*g-d*y*z-f*x*z-g*x*y-2*x*y*z
                for a in range(min(L-H,K)+1):
                    raw[i,I[a,H-J,J]] = comb(K,a)*t
    V = expand@raw
    for a,H,j in [(a,b+c,c) for a,b,c in sorted(S,key=lambda s:s[2])]:
        for u in range(j%2,j,2):
            V[:,I[a,H-j,j]] -= comb(H-u,(j-u)//2)*V[:,I[a,H-u,u]]
    assert np.min(V)>=0
    return V

M = [None]+[matrix(r) for r in range(1,20)]
scale = 1<<80
def inner_interval(A,B,C):
    # Closed interval strictly INSIDE all nonzero row intervals, on an exact grid.
    lo,hi = 1,scale-1
    for a,b,c in zip(A,B,C):
        if not b:
            return None
        if not c:
            lo=max(lo,(a*scale)//b+1)
        else:
            d=b*b-4*a*c
            if d<=0: return None
            s=isqrt(d*scale**2)
            lo=max(lo,(b*scale-s)//(2*c)+1)
            hi=min(hi,(b*scale+s-1)//(2*c))
        if lo>hi: return None
    return lo,hi

for e in (0,1):
    ids=[[i for i,(a,b,c) in enumerate(S) if a+b+c<=5+e and c%2==p] for p in (0,1)]
    H={(p,r):M[r][np.ix_(ids[p^(r%2)],ids[p])] for p in (0,1) for r in range(1,20)}
    Y=np.array([[int(S[i]==(0,5-2*j,e+2*j)) for j in range(3)] for i in ids[e]],dtype=object)
    extra=[]
    counts=Counter()
    todo=[((),e,Y)]
    while todo:
        tail,p,T=todo.pop()
        counts["opened"]+=1
        for r in range(1,20):
            V=H[p,r]@T
            A,B,C=V[np.any(V!=0,axis=1)].T
            if max(9*A-3*B+C)<0:
                counts["fixed"]+=1
                continue
            iv=inner_interval(A,B,C)
            if iv is not None:
                extra.append(iv)
                continue
            assert sum(tail)+r<=11
            todo.append(((r,)+tail,p^(r%2),V))
    # Stab the remaining intervals greedily, using the least denominator
    # for the common overlap of each group.
    pts=[Fraction(1,3)]
    rem=extra
    while rem:
        hi=min(b for a,b in rem)
        lo=max(a for a,b in rem if a<=hi)
        for k in range(1,100001):
            j=(lo*k+scale-1)//scale
            if j*scale<=hi*k:
                break
        else:
            raise ArithmeticError((lo,hi))
        pts.append(Fraction(j,k))
        rem=[(a,b) for a,b in rem if not a*k<=j*scale<=b*k]

    # Recheck the entire cover using ONLY the listed rational numerators.
    todo=[((),e,Y)]
    opened=Counter()
    passed=Counter()
    direct=[]
    while todo:
        tail,p,T=todo.pop()
        n=sum(tail)
        opened[n]+=1
        if n>=10+e and not p:
            a,b,c=(T[ids[0].index(I[0,0,0])]+T[ids[0].index(I[1,0,0])])
            direct.append((b*b-4*a*c,tail,(a,b,c)))
        for r in range(1,20):
            V=H[p,r]@T
            A,B,C=V[np.any(V!=0,axis=1)].T
            for z in pts:
                j,k=z.numerator,z.denominator
                if max(k*k*A-j*k*B+j*j*C)<0:
                    passed[str(z)]+=1
                    break
            else:
                assert n+r<=11
                todo.append(((r,)+tail,p^(r%2),V))
    print("e",e,"rational menu z=-w",list(map(str,pts)),"pass counts",dict(passed),
          "expanded",sorted(opened.items()),"short complete leftovers",len(direct),
          "minimum leftover (discriminant,word,ABC)",min(direct,default=None),flush=True)
    assert sum(opened.values())==counts["opened"]==(64,357)[e]
    assert sum(passed.values())==counts["fixed"]+len(extra)

    # Show the obstruction at the last unresolved singleton suffix. Its rows
    # are formal inputs, not candidate trees or counterexamples.
    T=Y.copy()
    p=e
    n=(6,11)[e]
    for _ in range(n):
        T=H[p,1]@T
        p^=1
    rows=[(S[i],tuple(v)) for i,v in zip(ids[p],T) if any(v)]
    bad=[(s,v) for s,v in rows if (not v[1] and any(v)) or v[1]**2<4*v[0]*v[2]]
    if bad:
        print("singleton suffix length",n,"individually obstructing row",bad[0])
    else:
        import sympy as sp
        lows=[]; highs=[]
        for s,(a,b,c) in rows:
            if c:
                d=sp.sqrt(b*b-4*a*c)
                lows.append(((b-d)/(2*c),s,(a,b,c)))
                highs.append(((b+d)/(2*c),s,(a,b,c)))
            else:
                lows.append((sp.Rational(a,b),s,(a,b,c)))
        print("singleton suffix length",n,"max lower for z",max(lows),
              "min upper for z",min(highs))
```
