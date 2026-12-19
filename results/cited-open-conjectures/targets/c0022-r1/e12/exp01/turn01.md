```python
from collections import Counter, defaultdict
from fractions import Fraction as F
from math import comb, isqrt
import numpy as np
from sympy import primerange

# Catalogue window: quotient diameter 5..14, quotient valency <=256.
K = 256
cat = {}
def add(name, b, c):
    b, c = tuple(b), tuple(c)
    if 5 <= len(b) <= 14 and b[0] <= K:
        assert len(b) == len(c) and c[0] == 1
        assert all(x > 0 for x in b+c)
        assert all(b[i]+c[i-1] <= b[0] for i in range(1,len(b)))
        cat.setdefault((b,c), name)

pp = sorted({int(p)**h for p in primerange(2,K+1) for h in range(1,9)
             if int(p)**h <= K})
for m in range(5,15):
    I, J = range(m), range(1,m+1)
    for n in (2*m,2*m+1):
        add(f"C({n})", [2]+[1]*(m-1), [1]*(m-1)+[2 if n==2*m else 1])
        add(f"folded cube({n})", [n-i for i in I],
            [i*(2 if i==m and n==2*m else 1) for i in J])
        add(f"halved cube({n})", [comb(n-2*i,2) for i in I],
            [comb(2*i,2) for i in J])
        add(f"folded halved cube({2*n})", [comb(2*n-2*i,2) for i in I],
            [comb(2*i,2)*(2 if i==m and n==2*m else 1) for i in J])
        add(f"folded J({2*n},{n})", [(n-i)**2 for i in I],
            [i*i*(2 if i==m and n==2*m else 1) for i in J])
    for q in range(2,K//m+2):
        add(f"H({m},{q})", [(m-i)*(q-1) for i in I], J)
    for n in range(2*m,m+K//m+1):
        add(f"J({n},{m})", [(m-i)*(n-m-i) for i in I], [i*i for i in J])
    add(f"Odd({m+1})", [m+1-(i+1)//2 for i in I], [(i+1)//2 for i in J])
    if m%2:
        s=(m+1)//2
        add(f"doubled Odd({s})", [s-(i+1)//2 for i in I], [(i+1)//2 for i in J])
    for q in pp:
        g=lambda i:(q**i-1)//(q-1)
        if m%2:
            k=g((m+1)//2)
            add(f"doubled Grassmann(q={q},d={m})",
                [k-g((i+1)//2) for i in I], [g((i+1)//2) for i in J])
        powers={1,q,q*q}
        if isqrt(q)**2==q:
            powers.update([isqrt(q),q*isqrt(q)])
        for p in powers:
            if p*g(m)<=K:
                add(f"dual polar(d={m},q={q},q^e={p})",
                    [p*q**i*g(m-i) for i in I], [g(i) for i in J])
        n=2*m
        while q*g(m)*g(n-m)<=K:
            add(f"Grassmann({q},{n},{m})",
                [q**(2*i+1)*g(m-i)*g(n-m-i) for i in I], [g(i)**2 for i in J])
            n+=1
for q in pp:
    add(f"split Cayley hexagon incidence({q})", [q+1]+[q]*5, [1]*5+[q+1])
    add(f"split Cayley hexagon flags({q})", [2*q]+[q]*5, [1]*5+[2])
add("dodecahedron",[3,2,1,1,1],[1,1,1,2,3])
add("Biggs-Smith",[3,2,2,2,1,1,1],[1,1,1,1,1,1,3])
add("Foster",[3,2,2,2,2,1,1,1],[1,1,1,1,2,2,2,3])
add("Ivanov-Ivanov-Faradzhev",[7,6,4,4,4,1,1,1],[1,1,1,2,4,4,6,7])

def shell_sizes(b,c):
    out=[1]
    for v,w in zip(b,c):
        z,rem=divmod(out[-1]*v,w)
        if rem: return None
        out.append(z)
    return out

def first_bad_p(b,c):
    d=len(b)
    B=np.array(b+(0,),dtype=object)
    C=np.array((0,)+c,dtype=object)
    A=b[0]-B-C
    U=np.eye(d+1,dtype=object)
    V=np.diag(A)+np.diag(B[:-1],1)+np.diag(C[1:],-1)
    for h in range(1,d):
        W=(A[:,None]-A[h])*V-B[h-1]*U
        W[:-1]+=B[:-1,None]*V[1:]
        W[1:]+=C[1:,None]*V[:-1]
        bad=np.argwhere((W<0)|(W%C[h+1]!=0))
        if len(bad):
            l,j=map(int,bad[0])
            return (h+1,j,l,str(F(W[l,j],C[h+1])))
        U,V=V,W//C[h+1]
    return None

def compare(b,c,r,t,d,js):
    # The non-fiber-constant Jacobi block is the leading m block for even
    # d, or the quotient with last diagonal decreased by rt for odd d.
    # Strict Jacobi interlacing makes its largest root theta_1.
    m=len(b); k=b[0]
    a=[k-b[i]-(c[i-1] if i else 0) for i in range(m)]
    if d%2: a.append(k-c[-1]-r*t)
    prod=[1]
    for v in b: prod.append(prod[-1]*v)
    def minors(x):
        n,s=x.numerator,x.denominator
        p=[1,n-a[0]*s]
        for i in range(1,len(a)):
            p.append((n-a[i]*s)*p[-1]-s*s*b[i-1]*c[i-1]*p[-2])
        return p
    lo,hi=F(0),F(k)
    for step in range(1,129):
        mid=(lo+hi)/2
        p=minors(mid)
        if min(p[1:])>0: hi=mid
        elif p[-1]==0 and min(p[:-1])>0: lo=hi=mid
        else: lo=mid
        if step not in (7,14,28,56,96,128) and lo!=hi: continue
        pl,ph=minors(lo),minors(hi)
        def box(j):
            # Above its largest zero the leading minor polynomial is
            # positive and increasing. Otherwise zero is a valid lower
            # bound for u_j(theta_1), but not necessarily for u_j(lo).
            l=(F(pl[j],lo.denominator**j*prod[j]) if min(pl[:j+1])>0 else F(0))
            return l,F(ph[j],hi.denominator**j*prod[j])
        x,X=box(1)
        signs=[]
        for j in js:
            y,Y=box(j); z=(d-j)**2
            bounds=((z*r-d*d*(r-1+Y),z*r-d*d*(r-1+y)),
                    (z*(r-1+x)-(d-1)**2*(r-1+Y),
                     z*(r-1+X)-(d-1)**2*(r-1+y)))
            signs.append(tuple(True if l>0 else False if h<=0 else None for l,h in bounds))
        if all(None not in v for v in signs):
            return signs,(str(lo),str(hi))
    return signs,(str(lo),str(hi))

counts=defaultdict(Counter)
examples={}
survivors=[]
unresolved=[]
for (b,c),name in cat.items():
    assert shell_sizes(b,c) is not None, (name,b,c)
    m=len(b); k=b[0]
    for d in (2*m,2*m+1):
        if d<11: continue
        for r in range(3,(d*d-1)//(4*(d-1))+1):
            js=[j for j in range(2,(d+1)//2) if r*j*(2*d-j)<d*d]
            assert js
            ts=(range(1,(k-c[-1])//(r-1)+1) if d%2 else
                ([c[-1]//r] if c[-1]%r==0 else []))
            for t in ts:
                N=counts[d]
                N["folded"]+=1
                if d%2:
                    B=b+((r-1)*t,)+c[::-1]
                    C=c+(t,)+b[::-1]
                else:
                    B=b+((r-1)*t,)+c[-2::-1]
                    C=c[:-1]+(t,)+b[::-1]
                if any(v<w for v,w in zip(B,B[1:])) or any(v>w for v,w in zip(C,C[1:])):
                    continue
                N["monotone"]+=1
                layers=shell_sizes(B,C)
                if layers is None: continue
                assert sum(layers)==r*sum(shell_sizes(b,c)) and layers[-1]==r-1
                N["integral"]+=1
                signs,bracket=compare(b,c,r,t,d,js)
                N["tested j"]+=len(js)
                if any(None in s for s in signs):
                    unresolved.append((name,d,r,t,js,signs,bracket))
                if any(s[0] is True for s in signs): N["beat d"]+=1
                win=[j for j,s in zip(js,signs) if s==(True,True)]
                if not win: continue
                N["beat both"]+=1
                witness=first_bad_p(B,C)
                key=name.split("(")[0],("bad p" if witness else "p OK")
                if key not in examples:
                    examples[key]=(name,d,r,t,win,bracket,B,C,witness)
                if witness is None:
                    N["p OK"]+=1
                    survivors.append((name,d,r,t,win))
print("Distinct realized quotient arrays in window:",len(cat))
print("d : folded, monotone, integral layers, tested j, arrays beating d, arrays beating both, winners passing all p")
keys=("folded","monotone","integral","tested j","beat d","beat both","p OK")
for d,N in sorted(counts.items()):
    print(d,*(N[k] for k in keys))
print("Totals:",*(sum(N[k] for N in counts.values()) for k in keys))
print("Unresolved algebraic comparisons:",len(unresolved),unresolved[:4])
print("First winner of each type (p witness is i,j,h,p_ij^h):")
for row in examples.values(): print(row)
print("Winners needing multiplicities:",len(survivors),survivors[:25])
```
