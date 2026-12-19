```python
from fractions import Fraction as F
from math import gcd, isqrt
from collections import Counter
import sympy as sp

# Primitive branch left open by the earlier tests: rational beta>2 and
# first multiplicity m1<k. First remove any assumption that theta1 is rational.
#
# The adjacency eigenvalues in Q-order are decreasing (dual first-difference
# Perron argument). They have the form f(i)=A+B*q^(-i)+C*q^i.
# Every Galois automorphism permutes them, fixes k, and preserves rational
# beta. Thus the differences of the permuted list are again a two-exponential
# sequence, with at most ONE sign change. The inverse permutation has the
# same property. In ranks 0,...,d this means both permutations increase
# to their maximum and then decrease.
#
# Such a permutation fixes a prefix and reverses the remaining suffix:
# if its last entry is s, every entry below s is on its increasing branch,
# while the inverse condition orders all entries above s decreasingly.
for d in (5,8,11,14):
    joint=set()
    for mask in range(1<<(d-1)):
        L=[i for i in range(1,d) if mask>>(i-1)&1]
        R=[i for i in range(d-1,0,-1) if not mask>>(i-1)&1]
        perm=[0]+L+[d]+R
        inv=[perm.index(i) for i in range(d+1)]
        peak=perm[-1]
        if inv[:peak+1]==sorted(inv[:peak+1]) and inv[peak:]==sorted(inv[peak:],reverse=True):
            joint.add(tuple(perm))
    assert joint=={tuple(range(s))+tuple(range(d,s-1,-1)) for s in range(1,d+1)}
    print("d",d,"permutations satisfying both one-turn conditions:",len(joint))

# Three consecutive fixed entries determine the entire sequence. Otherwise
# the reversed suffix contains >=3 entries (d>=5), and the permutation must
# agree everywhere with the continuation f(d+s-i). Since it fixes k=f(0),
# necessarily f(0)=f(d+s). But ONE such equality makes the whole profile
# reflection-symmetric, contradicting distinctness on a nontrivial suffix.
T,Z,B,C=sp.symbols("T Z B C",positive=True)  # T=q^i, Z=q^(d+s)
f=lambda T:B/T+C*T
assert sp.factor(f(T)-f(Z/T)-(T-Z/T)*(C-B/Z))==0
print("rational beta>2 forces every adjacency eigenvalue to be an integer")

# If m1<k the centered k-neighbor Gram matrix has a kernel on 1-perp:
# -1-1/t is a local eigenvalue. Thus eta=1/t is a positive integer.
# A hit requires q>eta. At eta=1 all gaps are >=1 and nondecreasing;
# g_d<=sqrt(2) from the terminal chord test, so no drop can occur.
#
# For eta>=2, write beta=p/r reduced and E=eta*p-r*(eta^2+1)>0.
# Exactly q-eta=E*q/[r*(q*eta-1)]. The positive decaying term in g_d
# and the terminal chord inequality give
#
# sqrt(1+1/eta) >= g_d > E*q^d/[r*eta*(q*eta-1)*(q^2-1)]
#                         > E*q^(d-1)/[r*(q^2-1)^2].
#
# q^(d-1)/(q^2-1)^2 is increasing on q>=2 for d>=11. This bounds
# E, eta, and d at fixed r, without any valency or graph-order cutoff.
q,D=sp.symbols("q D",positive=True)
assert sp.factor(sp.diff(q**(D-1)/(q*q-1)**2,q) /
                 (q**(D-2)/(q*q-1)**3) - ((D-5)*q*q-(D-1)))==0
cap=2000
stats=Counter()
mins={}
for d in range(11,100):
    if 2*2**(2*d-2)>=3*81*cap**2:
        break
    for eta in range(2,cap+1):
        den=eta**(2*d-1)
        factor=(eta*eta-1)**4*(eta+1)
        if cap*cap*factor<=den:
            break
        for r in range(1,cap+1):
            Emax=isqrt((r*r*factor-1)//den)
            v=r*(eta*eta+1)
            for p in range(v//eta+1,(v+Emax)//eta+1):
                if gcd(p,r)!=1:
                    continue
                stats["denominator candidates"]+=1
                beta=F(p,r)
                g=[F(1),F(1,eta)]
                for _ in range(2,d):
                    g.append(beta*g[-1]-g[-2])
                if g[-1]**2>1+g[1]:
                    continue
                stats["terminal chord passes"]+=1
                n=d-2
                if n*n*g[n]<=(2*n+1)*sum(g[:n]):
                    continue
                stats["chord and strict reversal"]+=1
                key=(d,eta)
                record=(r,p)
                mins[key]=min(mins.get(key,record),record)
print("all d>=11, denominator <=2000:",dict(stats))
print("smallest (denominator,numerator) surviving both tests by (d,eta):",mins)

# Integer primal spectral gaps delta_j obey r*(delta_(j-1)+delta_(j+1))
# =p*delta_j. Induction from the ends gives r^5 | delta_6 for every
# d>=11. The five neighboring pairs sum to (q^h+q^(-h))*delta_6.
# Thus 2k >= k-theta_d >= delta_6*(1+sum_{h=1}^5(q^h+q^-h)).
# For q>eta>=2 the last factor strictly exceeds 2047/32.
rmin=min(v[0] for v in mins.values()) if mins else cap+1
factor=1+sum(2**h+F(1,2**h) for h in range(1,6))
assert factor==F(2047,32)
lower=factor*rmin**5/2
print("necessary denominator >=",rmin,
      "; necessary integer valency >=",lower.numerator//lower.denominator+1)
print("Survivors are only (d,eta,beta) triples, not intersection arrays or graphs.")
```
