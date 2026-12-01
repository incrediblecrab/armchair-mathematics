```python
from math import comb, factorial
from itertools import permutations
from fractions import Fraction

# Let q be the last enlarged layer (ignore layer 1, which changes no flats).
# A potentially nonzero Newton exponent k satisfies sum_{i<=j} k_i <= j-1
# for each prefix j: a proper projected flag uses at most j-1 marked points,
# and projection onto the top of M_j adds no choices. If sum k < q-1,
# filling k_q up to equality preserves those constraints and increases its
# weight for w_q>0. Every filled index has the SAME nonzero flag coefficient:
# the q-1 specified marks form a Boolean coatom, since every prefix of j
# layers contains at most j-1 marks. A proper flag using all marks has to
# end at this coatom; an intermediate old top would spend rank on something
# other than a mark. Beyond q there are only free coloops. Consequently all
# maximum-weight terms coincide in direction, even for ties between weights.
#
# Compute this direction for every q and r<=80, rather than evaluating more N.
# It suffices to extract [binom(s,q-1)] for U_{q,q+s} + B_l, l=r-q.
# Use normalized A_d=(-1)^d [d+1]_x/(1+x)^d and F=A^{-1}.
# Write A(z)=sum A_d z^d/d!, F(z)=1/A(z), J(z)=integral_0^z A(u)du.
# In F*A=1, the leading contribution of proper uniform flats comes only
# from rank n=q-1, with Boolean restriction after any choice of coloops.
# Thus the EGF of the leading F-values on old-top flats + external coloops
# is -F^(n)(z) A'(z)/A(z). For H the last-gap factor is A_{d-1},
# giving G_n(z)=F^(n)(z)(A(z)-A'(z)J(z)/A(z)).
# A,J solve y''+y'+t y=0, so A^2-A'J=e^{-z} and
# G_n(z)=e^{-z} F(z) F^(n)(z). Hence
# G_n'=G_{n+1}+C G_n with C=F'/F-1, C(0)=0, C'=t+C+C^2.
R = 80
bits = factorial(R+1).bit_length()+3
t = 1 << bits
mask = t-1
choose = [[comb(i,j) for j in range(i+1)] for i in range(R+1)]
C = [0,t]
for j in range(1,R):
    C.append(C[j]+sum(choose[j][h]*C[h]*C[j-h] for h in range(1,j)))
F = [1]
for j in range(R):
    F.append(F[j]+sum(choose[j][h]*C[h]*F[j-h] for h in range(1,j+1)))

G = [F[:R]]
for l in range(1,R):
    G.append([G[l-1][n+1]+sum(choose[l-1][k]*C[k]*G[l-1-k][n]
                              for k in range(1,l))
              for n in range(R-l)])

def unpack(z,r,q):
    a = []
    for _ in range((r-1)//2+1):
        a.append(z & mask)
        z >>= bits
    # In a leading maximal flag the q core labels have their minimum last;
    # all l other labels are shuffled freely, so there are r!/q flags.
    assert z==0 and a[0]==1 and min(a)>0 and sum(a)<=factorial(r)//q
    return tuple(a)

def by_permutations(r):
    # Independent Thm 4.9 flag-h computation: reverse the saturated label
    # word so allowed descents are stable and cannot contain position 1.
    # Place the q core labels first in the ground-set order. After reversal
    # the letter 1 precedes every other member of [q].
    a = [[0]*((r-1)//2+1) for q in range(r)]
    for w in permutations(range(1,r+1)):
        des = sum(1<<j for j in range(r-1) if w[j]>w[j+1])
        if des & 1 or des & (des<<1):
            continue
        qmax = min(w[:w.index(1)],default=r+1)-1
        for q in range(qmax):
            a[q][des.bit_count()] += 1
    return list(map(tuple,a))

def sign(g,p,shift):
    # Positive scaling by the denominator to the full degree.
    z = g[-1]
    for j,c in enumerate(g[-2::-1],1):
        z = z*p+(c << (j*shift))
    return (z>0)-(z<0)

def cuts_for(gs,r):
    d = (r-1)//2
    if d<=1:
        return ()
    # Try the two extremes first only for speed. Every chosen separator
    # must pass an exact integer sign test against every q.
    order = [gs[0],gs[-1]]+gs[1:-1]
    for parts in (4,16,64,256):
        need = (-1)**(d-1)
        cuts = []
        for e in range(14,-r-6,-1):
            for j in range(parts-1,-1,-1):
                f = -Fraction(parts+j,parts)*Fraction(2)**e
                shift = f.denominator.bit_length()-1
                if all(sign(g,f.numerator,shift)==need for g in order):
                    cuts.append(f)
                    need *= -1
                    if len(cuts)==d-1:
                        return tuple(cuts)
    return None

checked = 0
for r in range(2,R+1):
    gs = [unpack(G[r-q][q-1],r,q) for q in range(1,r+1)]
    if r<=9:
        assert gs==by_permutations(r)
    if r==9:
        assert tuple(65536*v for v in gs[-1]) == (
            65536,16187392,247136256,521273344,90767360)
    if r==11:
        assert tuple(1048576*v for v in gs[-1]) == (
            1048576,1062207488,46930067456,330812096512,430191935488,52975108096)
    cuts = cuts_for(gs,r)
    if cuts is None:
        import sympy as sp
        u = sp.Symbol("u")
        print("common grid inconclusive at rank",r,flush=True)
        for q,g in enumerate(gs,1):
            if cuts_for([g],r) is not None:
                continue
            P = sp.Poly.from_list(g[::-1],u,domain=sp.ZZ).sqf_part()
            counts = P.degree(),P.count_roots(-sp.oo,sp.oo),P.count_roots(-sp.oo,0)
            print("individual leading direction q",q,"Sturm",counts,flush=True)
            if counts[1]<counts[0]:
                print("candidate family: only b_q=1+N varies; gamma limit",g,flush=True)
                break
        break
    checked += r
    if r in (9,11,20,40,60,80):
        print("rank",r,"all",r,"last-layer directions pass; cumulative",checked,
              "cuts",tuple(map(str,cuts)) if r in (11,80) else len(cuts),flush=True)
else:
    print("Every last-layer leading direction passes at every rank 2..80;",
          checked,"rank/last-layer pairs. Permutation enumeration agrees through rank 9.")
```
