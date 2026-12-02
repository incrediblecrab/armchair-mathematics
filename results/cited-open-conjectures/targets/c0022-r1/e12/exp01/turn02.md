```python
from collections import Counter
from fractions import Fraction as F
import numpy as np
from sympy import Poly, symbols, primerange, ZZ

# Independently reconstruct the diameter-13 flag-quotient winners.
# Resolve multiplicities by reducing the cosine norm modulo EVERY
# irreducible factor, rather than estimating a multiplicity numerically.
X = symbols("X")
P = lambda z: Poly(z, X, domain=ZZ)
qs = sorted({int(p)**h for p in primerange(2,129) for h in range(1,8)
             if int(p)**h <= 128})

def winner(q,t):
    # Leading principal minors at n/s, homogenized by s^i.
    def minors(z):
        n,s = z.numerator,z.denominator
        v = [1,n]
        for i in range(1,7):
            a = q-1 if i<6 else 2*q-2-3*t
            bc = 2*q if i in (1,6) else q
            v.append((n-a*s)*v[-1] - bc*s*s*v[-2])
        return v
    def boxes(z):
        v=minors(z)
        return z/(2*q), F(v[2],2*q*q*z.denominator**2)
    lo,hi=F(0),F(2*q)
    for it in range(200):
        mid=(lo+hi)/2
        v=minors(mid)
        if min(v[1:])>0: hi=mid
        elif v[-1]==0 and min(v[:-1])>0: lo=hi=mid
        else: lo=mid
        if it%6!=5 and lo!=hi: continue
        x,y=boxes(lo); X1,Y=boxes(hi)
        if lo<(q-1)/F(2): continue  # u2 is increasing on this bracket
        bot=(25-169*Y,121*x-144*Y-46)
        top=(25-169*y,121*X1-144*y-46)
        if max(map(abs,bot+top))==0 or min(top)<=0: return False,None
        if min(bot)>0: return True,(lo,hi,bot)
    raise ArithmeticError(("unresolved",q,t))

def p_ok(q,t):
    b=[2*q]+[q]*5+[2*t,2]+[1]*5+[0]
    c=[0]+[1]*5+[2,t]+[q]*5+[2*q]
    B,C = np.array(b,dtype=object),np.array(c,dtype=object)
    A=2*q-B-C
    U=np.eye(14,dtype=object)
    V=np.diag(A)+np.diag(B[:-1],1)+np.diag(C[1:],-1)
    for i in range(1,13):
        W=(A[:,None]-A[i])*V-B[i-1]*U
        W[:-1]+=B[:-1,None]*V[1:]
        W[1:]+=C[1:,None]*V[:-1]
        if np.any((W<0)|(W%C[i+1]!=0)): return False
        U,V=V,W//C[i+1]
    return True

counts=Counter()
patterns=Counter()
example=None
survivors=[]
for q in qs:
    # v[j] is the monic leading minor. For j>=1, u_j=v[j]/(2q^j).
    v=[P(1),P(X)]
    for i in range(1,6):
        v.append(P(X-q+1)*v[-1]-(2*q if i==1 else q)*v[-2])
    norm=P(4*q**6)+v[6]**2
    for j in range(1,6):
        norm+=2*q**(6-j)*v[j]**2
    order=(q+1)**2*(q**4+q**2+1)
    for t in range(2,q//2+1):
        won,cert=winner(q,t)
        if not won: continue
        counts["beat both"]+=1
        goodp=p_ok(q,t)
        counts["p OK"]+=int(goodp)
        char=P(X-2*q+2+3*t)*v[6]-2*q*v[5]
        factors=char.factor_list()[1]
        assert sum(f.degree() for f,e in factors if e==1)==7
        reasons=[]
        for f,e in factors:
            # m(lambda) = 2*order*4*q^6 / norm(lambda):
            # the reflected half contributes 1/2 of the first half's norm.
            rem=norm.rem(f)
            if rem.degree()>0:
                reasons.append("irrational")
            else:
                mult=F(8*order*q**6,int(rem.LC()))
                reasons.append("OK" if mult.denominator==1 and mult>0
                               else "nonintegral or nonpositive")
        passes=all(s=="OK" for s in reasons)
        counts["m OK"]+=int(passes)
        counts["p and m OK"]+=int(goodp and passes)
        if goodp:
            patterns[tuple(sorted(f.degree() for f,e in factors)),
                     tuple(sorted(set(reasons)))]+=1
            if example is None:
                example=(q,t,cert,char.as_expr(),norm.rem(factors[0][0]).as_expr(),
                         reasons)
        if goodp and passes: survivors.append((q,t))
print("Independent exact multiplicity sieve:",dict(counts))
print("Factor degree patterns and multiplicity results among p-integral winners:")
for pair,count in sorted(patterns.items()): print(count,pair)
print("First p-integral example (q,t,theta bracket and lower bounds for both "
      "endpoint differences, new characteristic polynomial, norm remainder, verdict):")
print(example)
print("Remaining (q,t):",survivors)

# An obstruction not limited by valency: a diameter-13 cover lifts all
# triangles, so each edge of the incidence graph's line graph lifts
# inside one of the two lifted star cliques through each flag vertex.
# Hence A+2I=N N^T for vertex-versus-lifted-clique incidence N.
# Test the incompatible eigenvalue exactly, symbolically for every q,t.
from sympy import factor
q,t=symbols("q t")
v=[1,-2]
for i in range(1,6):
    v.append(factor((-2-(q-1))*v[-1]-(2*q if i==1 else q)*v[-2]))
fminus2=factor((-2-(2*q-2-3*t))*v[6]-2*q*v[5])
print("Leading minors at -2:",v)
print("Monic degree-7 nonfiber polynomial at -2:",fminus2,
      "; positive value forces a real root strictly below -2.")
```
