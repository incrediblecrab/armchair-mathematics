```python
from math import comb, frexp
from fractions import Fraction
from functools import cache
from collections import Counter
import numpy as np

# Certify entire infinite tails in m, not just individual values of m.
# If G_m=sum_a [m choose a]_q C_a, the ratio [m choose a]/[M choose a]
# is nondecreasing in a <= M for m >= M. Thus correctly signed tail
# sums at M remain correctly signed at all m >= M (summation by parts).
CAP = 40
QS = (2, 3, 4, 5, 8)

def mul(a,b):
    c = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            c[i+j] += x*y
    return c

def addto(a,b,c):
    for i,v in enumerate(b):
        a[i] += c*v

def gap(e):
    # Gamma of 1+x+...+x^e in symmetry degree e.
    return [(-1)**i*comb(e-i,i) for i in range(e//2+1)]

def jump(f,d,aug):
    return [(-1)**(d+1)*v for v in mul(f,gap(d-1+aug))]

# F=D^{-1}, H=F U. A proper rank-s flat contributes jump(F_s,R-s,aug)
# to the new top, with aug=1 for F and aug=0 for H.
FB = [[1]]
BHF, BFF = {}, {}
for r in range(1,CAP+1):
    p = [0]*(r//2+1)
    for s in range(r):
        BHF[r,s] = jump(FB[s],r-s,0)
        BFF[r,s] = jump(FB[s],r-s,1)
        addto(p,BFF[r,s],comb(r,s))
    FB.append(p)

def signrows(g):
    # Approximation only proposes dyadics; every accepted sign is exact.
    d = len(g)-1
    z = sorted(abs(x.real) for x in np.roots(np.array(g[::-1],dtype=float)/max(g)))
    for prec in (5,10,20,40):
        rows = [[1]+[0]*d]
        for j in range(1,d):
            v = (z[j-1]*z[j])**0.5
            den = 1 << max(0,prec-frexp(v)[1])
            t = Fraction(-round(v*den),den)
            rows.append([(-1)**j*t.numerator**i*t.denominator**(d-i)
                         for i in range(d+1)])
        rows.append([0]*d+[1])
        if min(project(g,rows)) > 0:
            return rows
    raise ArithmeticError(("failed to separate Boolean reference",g))

def project(p,rows):
    return [sum(x*y for x,y in zip(p,row)) for row in rows]

rows = {r:signrows(FB[r-1]) for r in range(5,CAP+1)}
eb = {(r,s):project(BHF[r,s],rows[r]) for r in rows for s in range(r)}

def finite_sturm(g):
    # Certified fixed-point bounds for the monic negative-remainder chain.
    if min(g) <= 0:
        return False
    for bits in (192,384,768,1536):
        S = 1 << bits
        def bound(p):
            return [x*S//p[-1] for x in p],[-((-x*S)//p[-1]) for x in p]
        al,au = bound(g)
        bl,bu = bound([i*g[i] for i in range(1,len(g))])
        while len(bl)>1:
            cl,cu = al[-2]-bu[-2],au[-2]-bl[-2]
            if cl<0:
                break
            lo = [((bl[i-1] if i else 0)-au[i])*S+cl*bl[i] for i in range(len(bl)-1)]
            hi = [((bu[i-1] if i else 0)-al[i])*S+cu*bu[i] for i in range(len(bu)-1)]
            if min(lo)<=0:
                break
            al,au = bl,bu
            bl = [v*S//hi[-1] for v in lo[:-1]]+[S]
            bu = [-((-v*S)//lo[-1]) for v in hi[:-1]]+[S]
        else:
            return True
    from sympy import Poly, symbols, ZZ, oo
    t = symbols("t")
    p = Poly.from_list(g[::-1],gens=t,domain=ZZ)
    sf = p.sqf_part()
    return int(sf.count_roots(-oo,0)) == int(sf.degree()) and sf.eval(0) != 0

def run():
    overall = Counter()
    for q in QS:
        sizes = [(q**a-1)//(q-1) for a in range(CAP+60)]
        ga,span = [],[]
        for b,n in enumerate(sizes):
            ga.append([1] if b==0 else
                      [1]+[ga[b-1][a-1]+q**a*ga[b-1][a] for a in range(1,b)]+[1])
            if b<CAP:
                span.append([comb(n,s)-sum(ga[b][a]*span[a][s] for a in range(b))
                             for s in range(CAP)])
        stats = Counter()
        worst = None
        for k in range(1,CAP):
            full = {}
            def independent(a,s):
                return s-a<k or s==sizes[a]==a+k
            def ordinary_count(m,s):
                return sum(ga[m][a]*span[a][s] for a in range(min(s,m)+1)
                           if independent(a,s))
            def bottom(m,r,aug):
                p = [0]*((r-1+aug)//2+1)
                B = BFF if aug else BHF
                for s in range(r):
                    addto(p,B[r,s],ordinary_count(m,s))
                for a,f in full.items():
                    if a<=m and a+k<r:
                        addto(p,jump(f,r-a-k,aug),ga[m][a])
                return p
            for a in range(2,CAP-k):
                if sizes[a]>a+k:
                    full[a] = bottom(a,a+k,1)
            for R in range(5,CAP+1):
                amin = next(a for a,n in enumerate(sizes) if n>=R)
                if R-amin<=k:
                    continue # Uniform for every feasible m, by the rank formula.
                m0 = max(5,amin,R-k)
                d = (R-1)//2
                C = []
                for a in range(R):
                    c = [0]*(d+1)
                    for s in range(a,min(R,a+k+1)):
                        if independent(a,s):
                            addto(c,eb[R,s],span[a][s])
                    if a in full and a+k<R:
                        addto(c,project(jump(full[a],R-a-k,0),rows[R]),1)
                    C.append(c)
                lastbad = max((a for a,c in enumerate(C) if min(c)<0),default=-1)
                for m in range(m0,len(ga)):
                    vals = [0]*(d+1)
                    tails = True
                    for a in range(min(m,R-1),-1,-1):
                        addto(vals,C[a],ga[m][a])
                        tails &= min(vals)>=0
                    if min(vals)<=0:
                        g = bottom(m,R,0)
                        assert project(g,rows[R]) == vals
                        if not finite_sturm(g):
                            print("RECHECK", (q,m,k,R), "gamma ascending", g, flush=True)
                            return
                        stats["finite_Sturm"] += 1
                    if tails and m>=lastbad and min(vals)>0:
                        stats["infinite_tails"] += 1
                        stats["tail_starts_at_first_m"] += int(m==m0)
                        stats["finite_m_below_tail"] += m-m0
                        item = (m-m0,m,k,R)
                        if worst is None or item>worst:
                            worst = item
                        break
                else:
                    print("UNCERTIFIED TAIL",q,k,R,flush=True)
                    return
        print("q",q,dict(stats),"max(prefix length,M,k,R)",worst,flush=True)
        overall.update(stats)
    print("ALL-m CERTIFICATES",dict(overall),flush=True)

run()
```
