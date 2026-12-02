```python
from collections import defaultdict
from functools import cache
from fractions import Fraction
from itertools import accumulate
from math import comb, factorial, gcd
import sympy as sp

@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k in (0,n):
        return 1
    return gb(q,n-1,k-1)+q**k*gb(q,n-1,k)

def generic_flags(q,k):
    proper = [(j,b,c) for j in range(3) for b in range(3)
              for c in range(min(k,3-j-b)+1)]
    f = defaultdict(int)
    def visit(j,b,c,flag,n):
        f[flag] += n
        for J,B,C in proper:
            if J>=j and B>=b and C>=c and J+B+C>j+b+c:
                visit(J,B,C,flag+((J+B+C,J),),
                      n*gb(q,2-j,J-j)*gb(q,2-b,B-b)*comb(k-c,C-c))
    visit(0,0,0,(),1)
    return f

def graph_flags(q,d,e):
    generators = [1,2,12 if d else 4,12 if d else 8]
    def counts(at_J):
        M = [0]*16
        for m in reversed(range(16)):
            h = m.bit_count()
            if at_J:
                n = (q*q+q+1,q+1,1)[(m&3).bit_count()]
            elif h==0:
                n = (q*q+1)*(q*q+q+1)
            elif h==1:
                n = 1+q*(q+1)**2
            elif h==2:
                n = 2*q*q+q+1 if d and m==12 else (q+1)**2
            elif h==3:
                n = 2*q+1 if d and m&12==12 else q+1
            else:
                n = e
            n -= sum((g&m)==m and (not at_J or i>=2) for i,g in enumerate(generators))
            M[m] = n-sum(M[v] for v in range(m+1,16) if v&m==m)
        return M
    total = counts(False)
    at = counts(True) if d else [0]*16
    lines = [(2,q+1,q+1,0,1),(0,q+1,0,0,3)]
    for m in range(16):
        for hit,N in [(0,total[m]-at[m]),(1,at[m])]:
            n = m.bit_count()-hit
            if n>=2 and N:
                lines.append((m&1,n,m&1,(q-3+d) if m==15 else 0,N))
    F = defaultdict(int)
    bad = [0,0,0]
    for j,n,nt,b,N in lines:
        n2 = [0,1,q+1][j]
        bad[0] += N*b
        bad[1] += N*b*(n-nt)
        bad[2] += N*b*nt
        for p,a in [((),1),(((1,1),),nt),(((1,0),),n-nt)]:
            for s,c in [((),1),(((3,2),),n2),(((3,1),),q+1-b-n2)]:
                F[p+((2,j),)+s] += N*a*c
    F[()] = 1
    F[((3,2),)] = q+1
    F[((3,1),)] = q**3+q*q-bad[0]
    for j,n in enumerate([3*(q+1)-d,q+1]):
        k = q+1 if j else 1
        F[((1,j),)] = n
        F[((1,j),(3,2))] = n*k
        F[((1,j),(3,1))] = n*(q*q+q+1-k)-bad[1+j]
    return F

@cache
def weight(q,i,tail):
    r,j = tail[0]
    D = 9-i-r
    if not D:
        return (1,)
    diff = [0]*(D+2)
    for move in range(min(2,len(tail))):
        R,J = tail[move]
        for l in range(6-i):
            h = l+R-r
            if h:
                n = gb(q,5-i,l)*q**((2-J)*l)*(1 if h%2 else -1)
                width = h if h==D else h+1
                for a,c in enumerate(weight(q,i+l,tail[move:])):
                    diff[a] += n*c
                    diff[a+width] -= n*c
    return tuple(accumulate(diff[:D]))

def gamma(q,F):
    H = [0]*9
    for flag,n in F.items():
        if n:
            for a,c in enumerate(weight(q,0,((0,0),)+flag+((4,2),))):
                H[a] += n*c
    g = []
    for a in range(5):
        c = H[a]
        g.append(c)
        for i in range(9-2*a):
            H[a+i] -= c*comb(8-2*a,i)
    assert not any(H)
    return g

def fit(vals):
    v = list(vals)
    B,res = [1],[0]*len(v)
    for i in range(len(res)):
        s,r = divmod(v[0],factorial(i))
        assert not r
        for j,c in enumerate(B):
            res[j] += s*c
        B = [a-i*b for a,b in zip([0]+B,B+[0])]
        v = [b-a for a,b in zip(v,v[1:])]
    return res

z,w = sp.symbols("z w")
families = {}
v = [[gamma(q,generic_flags(q,k)) for q in range(2,25)] for k in range(4)]
families["generic"] = []
for r in range(5):
    qpol = [fit([6*row[r] for row in rows]) for rows in v]
    coeff = {(i,j):b for i,col in enumerate(zip(*qpol))
             for j,b in enumerate(fit(col)) if b}
    families["generic"].append(sp.Poly.from_dict(coeff,(z,w),domain=sp.ZZ))
for key in [(0,0),(0,1),(0,2),(1,1)]:
    rows = [gamma(q,graph_flags(q,*key)) for q in range(2,29)]
    families[key] = [sp.Poly.from_list(fit([row[r] for row in rows])[::-1],z,domain=sp.ZZ)
                     for r in range(5)]

# Seek the short certificate g_i^2 > 4*g_{i-1}*g_{i+1} on the entire
# orthant. These are quadratic, not degree-six discriminant inequalities.
for key,P in families.items():
    print("family",key,"minimum nonzero coefficient of each gamma entry:",
          [int(min(f.coeffs())) for f in P],flush=True)
    for i in range(1,4):
        A,B = P[i]**2,P[i-1]*P[i+1]
        Q = A-4*B
        ratio,where = min((Fraction(int(A.coeff_monomial(m)),int(b)),m)
                          for m,b in B.terms() if b>0)
        print("i",i,"Q degrees,terms,min_nonzero,negative,TC:",
              Q.degree_list(),len(Q.terms()),int(min(Q.coeffs())),
              sum(1 for c in Q.coeffs() if c<0),int(Q.TC()),
              "sharp coefficient-ratio lower bound",ratio,"at",where,flush=True)

for name,g in (
    [(("generic",4,p),gamma(4,generic_flags(4,4**p))) for p in (1,2,3)]
    +[(("graphs",5,u),gamma(5,graph_flags(5,*key)))
      for u,key in [(0,(0,2)),(1,(0,0)),(2,(1,1))]]):
    c = gcd(*g)
    print(name,"content",c,"primitive gamma ascending",tuple(a//c for a in g))
```
