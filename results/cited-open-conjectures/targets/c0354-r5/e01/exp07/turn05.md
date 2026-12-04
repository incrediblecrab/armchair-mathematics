```python
from math import comb
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Fix the private slacks x=p+2r, y=q+2b, but allow p and q to vary
# independently without an upper bound. On a trace with quota offset j,
# the exact private count is low(p+2r,r-j).
@cache
def low(m, h):
    return sum(comb(m, i) for i in range(min(m, h)+1))

@cache
def axis(r, k, D, lo, hi):
    # For every allocation a, bound low(p+2r,D)/low(p+2a,a)
    # uniformly on this target interval. None denotes an infinite bound.
    out = []
    for a in range(k+1):
        if hi is not None:
            out.append(max(Fraction(low(p+2*r,D),low(p+2*a,a))
                           for p in range(lo,hi+1)))
        elif D > a:
            out.append(None)
        else:
            # Vandermonde: coefficient of C(p-lo,i) in the numerator
            # is low(lo+2r,D-i); all basis elements are nonnegative.
            out.append(max((Fraction(low(lo+2*r,D-i),low(lo+2*a,a-i))
                            for i in range(D+1)), default=Fraction(0)))
    return out

unit = 1 << 40
@cache
def cost(s,r,b,I,J):
    g = s//2
    k = r+b+g
    fi = [axis(r,k,r+i-g,*I) for i in range(2*g+1)]
    fj = [axis(b,k,b+j-g,*J)[::-1] for j in range(2*g+1)]
    tab = np.zeros((2*g+1,2*g+1),dtype=np.int64)
    for i,A in enumerate(fi):
        for j,B in enumerate(fj):
            if r+i-g<0 or b+j-g<0:
                continue
            # Each trace may use a different split: the SAME best product
            # bounds every split at the actual p,q. Sum the resulting ratios.
            w = min((a*b0 for a,b0 in zip(A,B)
                     if a is not None and b0 is not None),default=None)
            if w is None:
                tab[i,j]=unit+1
            else:
                den = w.denominator << (s%2)
                tab[i,j]=min(unit+1,(w.numerator*unit+den-1)//den)
    return tab

def children(I):
    a,b = I
    if b is None:
        if a>=64:
            return []
        return [(a,2*a-1),(2*a,None)]
    if a==b:
        return []
    c=(a+b)//2
    return [(a,c),(c+1,b)]

def priority(I):
    lo,hi=I
    if hi is None:
        return (2,-lo) if lo<64 else (-1,0)
    return (1,hi-lo) if hi>lo else (-1,0)

totals=Counter()
examples=[]
for s in range(4,14):
    g=s//2
    subtotal=Counter()
    for u in range(1,g+1):
        v=s-u
        grid=[(i,j) for i in range(u+1) for j in range(v+1)]
        W=np.array([comb(u,i)*comb(v,j) for i,j in grid],dtype=np.int64)
        seeds=[]
        profiles=[]
        for h,k0 in grid:
            ov=max(0,2*h-u)+max(0,2*k0-v)
            for d in range(1,ov//2+1):
                seeds.append((d,h,k0))
                profiles.append([g+d if i>=h and j>=k0 else
                                 g-max(0,d-max(0,i+h-u)-max(0,j+k0-v))
                                 for i,j in grid])
        H=np.array(profiles,dtype=np.intp)
        depths=np.array([z[0] for z in seeds])
        for r,b in ((0,0),(0,2),(2,2)):
            pairs=[(i,j) for i,(d,h,k0) in enumerate(seeds)
                   for j,(f,h1,k1) in enumerate(seeds)
                   if (r!=b or i<=j) and max(d,f)>=2
                   and ((h and h1) or (k0 and k1))]
            if not pairs:
                continue
            root=np.array(pairs,dtype=np.intp)
            stack=[((2,None),(2,None),root)]
            unresolved=set()
            finite_checks=0
            while stack:
                I,J,ids=stack.pop()
                if I[1] is not None:
                    ids=ids[2*depths[ids[:,0]]<=I[1]]
                if J[1] is not None:
                    ids=ids[2*depths[ids[:,1]]<=J[1]]
                if not len(ids):
                    continue
                if I[0]==I[1] and J[0]==J[1]:
                    p,q=I[0],J[0]
                    K=r+b+g
                    B,a=max((low(p+2*a,a)*low(q+2*(K-a),K-a)<<(s%2),a)
                            for a in range(K+1))
                    P=[[low(p+2*r,r+int(i)-g) for i in row] for row in H]
                    Q=[[low(q+2*b,b+int(i)-g) for i in row[::-1]] for row in H]
                    weights=W.tolist()
                    for i,j in ids:
                        F=sum(w*l*m for w,l,m in zip(weights,P[i],Q[j]))
                        if F>B:
                            good=[(ii,jj,p+int(2*r)-(r+int(hp)-g),
                                   q+int(2*b)-(b+int(hq)-g))
                                  for (ii,jj),hp,hq,L,M in
                                  zip(grid,H[i],H[j,::-1],P[i],Q[j]) if L and M]
                            mi=min(max(0,l+ll-p-2*r)+max(0,ii+i2-u)+max(0,jj+j2-v)
                                   for ii,jj,l,m in good for i2,j2,ll,mm in good)
                            mo=min(max(0,m+mm-q-2*b)+max(0,u-ii-i2)+max(0,v-jj-j2)
                                   for ii,jj,l,m in good for i2,j2,ll,mm in good)
                            assert mi>=p and mo>=q
                            print("WIN p,x,q,y,u,v,seeds,F,product,active split,minima:",
                                  p,p+2*r,q,q+2*b,u,v,seeds[i],seeds[j],F,B,
                                  (p+2*a,q+2*(K-a)),(mi,mo),flush=True)
                            raise SystemExit
                    finite_checks+=len(ids)
                    continue
                tab=cost(s,r,b,I,J)
                assert (unit+1)*(1<<s)<2**63
                bounds=tab[H[ids[:,0]],H[ids[:,1],::-1]] @ W
                bad=ids[bounds>unit]
                if not len(bad):
                    continue
                left=priority(I)>=priority(J)
                sub=children(I if left else J)
                if sub:
                    stack.extend((child,J,bad) if left else (I,child,bad)
                                 for child in sub)
                else:
                    unresolved.update((int(i),int(j)) for i,j in bad)
                    if len(examples)<4:
                        i,j=bad[0]
                        examples.append((s,u,v,r,b,seeds[i],seeds[j],I,J))
            subtotal["seed/slack cases"]+=len(root)
            subtotal["not certified on full quadrant"]+=len(unresolved)
            subtotal["exact singleton evaluations"]+=finite_checks
    totals.update(subtotal)
    print("shared size",s,dict(subtotal),flush=True)
print("totals",dict(totals),"first unresolved boxes",examples)
```
