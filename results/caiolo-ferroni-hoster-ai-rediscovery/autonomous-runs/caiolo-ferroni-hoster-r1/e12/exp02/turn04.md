```python
from functools import cache
from itertools import accumulate
from math import comb, factorial
from collections import defaultdict
import sympy as sp

@cache
def gb(q,n,k):
    if k < 0 or k > n:
        return 0
    if k in (0,n):
        return 1
    return gb(q,n-1,k-1)+q**k*gb(q,n-1,k)

def patchflags(q,d,e):
    # d: the two graph lines intersect. e: number of eigenlines of C.
    # Bit order T,B,graph(I),graph(C); J is the intersection when d=1.
    gen = [1,2,12 if d else 4,12 if d else 8]
    def support_counts(through_J):
        exact = [0]*16
        for m in reversed(range(16)):
            h = m.bit_count()
            if through_J:
                n = (q*q+q+1,q+1,1)[(m&3).bit_count()]
            elif h==0:
                n = (q*q+1)*(q*q+q+1)
            elif h==1:
                n = 1+(q+1)*(q*q+q)
            elif h==2:
                n = 2*q*q+q+1 if d and m==12 else (q+1)**2
            elif h==3:
                n = 2*q+1 if d and m&12==12 else q+1
            else:
                n = e
            n -= sum(1 for i,g in enumerate(gen) if m&g==m and (not through_J or i>=2))
            exact[m] = n-sum(exact[v] for v in range(m+1,16) if v&m==m)
        return exact
    allsec = support_counts(False)
    atJ = support_counts(True) if d else [0]*16
    # (intersection dimension with T, #marked points, #points in T,
    #  #nonspanned planes above this line, multiplicity)
    lines = [(2,q+1,q+1,0,1),(0,q+1,0,0,3)]
    for m in range(16):
        for jhit,count in [(0,allsec[m]-atJ[m]),(1,atJ[m])]:
            n = m.bit_count()-jhit
            if count and n>=2:
                j = m&1
                bad = q+1-(3 if d else 4) if m==15 else 0
                lines.append((j,n,j,bad,count))
    F = defaultdict(int)
    badplanes = 0
    badpointflags = [0,0]
    for j,n,nt,bad,num in lines:
        n2 = [0,1,q+1][j]
        badplanes += num*bad
        badpointflags[0] += num*bad*(n-nt)
        badpointflags[1] += num*bad*nt
        for lhs,lc in [((),1),(((1,1),),nt),(((1,0),),n-nt)]:
            for rhs,rc in [((),1),(((3,2),),n2),(((3,1),),q+1-bad-n2)]:
                F[lhs+((2,j),)+rhs] += num*lc*rc
    F[()] = 1
    F[((3,2),)] = q+1
    F[((3,1),)] = q**3+q*q+q+1-(q+1)-badplanes
    for j,n in enumerate([3*(q+1)-d,q+1]):
        k = q+1 if j else 1
        F[((1,j),)] = n
        F[((1,j),(3,2))] = n*k
        F[((1,j),(3,1))] = n*(q*q+q+1-k)-badpointflags[j]
    return F

def gammas(q):
    @cache
    def weight(i,tail):
        rank,j = tail[0]
        D = 9-i-rank
        if not D:
            return [1]
        diff = [0]*(D+2)
        for move in range(min(2,len(tail))):
            R,J = tail[move]
            for l in range(6-i):
                h = l+R-rank
                if not h:
                    continue
                n = gb(q,5-i,l)*q**((2-J)*l)*(1 if h%2 else -1)
                # Earlier steps use -A; at the last strict step combine
                # -A[F,top] with the possibility of ending via Z(-x)[F,top].
                width = h if h==D else h+1
                for a,c in enumerate(weight(i+l,tail[move:])):
                    diff[a] += n*c
                    diff[a+width] -= n*c
        res = list(accumulate(diff[:D]))
        assert res==res[::-1]
        return res
    out = {}
    for d,e in [(0,0),(0,1),(0,2),(1,1)]:
        F = patchflags(q,d,e)
        if q==5:
            print("q5 d,e",d,e,"patch rank counts",
                  [sum(v for k,v in F.items() if len(k)==1 and k[0][0]==r)
                   for r in (1,2,3)])
        H = [0]*9
        for k,m in F.items():
            if m:
                for a,v in enumerate(weight(0,((0,0),)+k+((4,2),))):
                    H[a] += m*v
        g = []
        for a in range(5):
            c = H[a]
            g.append(c)
            for b in range(9-2*a):
                H[a+b] -= c*comb(8-2*a,b)
        assert not any(H)
        out[d,e] = tuple(g)
    return out

z,t = sp.symbols("z t")
Z = sp.Poly(z,z,domain=sp.ZZ)
def fit(v):
    v = list(v)
    ans,basis = 0*Z,Z**0
    for a in range(len(v)):
        coeff,r = divmod(v[0],factorial(a))
        assert not r
        ans += coeff*basis
        basis *= Z-a
        v = [b-a for a,b in zip(v,v[1:])]
    return ans
def discr(fs):
    e,d,c,b,a = fs
    I = 12*a*e-3*b*d+c*c
    J = 72*a*c*e+9*b*c*d-27*a*d*d-27*b*b*e-2*c**3
    return 4*I**3-J**2
def sturm(g):
    G = sp.Poly.from_list(list(reversed(g)),t,domain=sp.QQ)
    seq = G.sturm()
    def V(v):
        v = [s for s in v if s]
        return sum(a!=b for a,b in zip(v,v[1:]))
    return V([(-1)**s.degree()*sp.sign(s.LC()) for s in seq]), V([sp.sign(s.eval(0)) for s in seq])
# A patch flag count has degree <=6 (or check the explicit incidence formulas).
# Outside flags have Gaussian degree <=10 and lift exponent <=2*5.
data = {q:gammas(q) for q in range(2,34)}
expected = {(0,2):(48160552978515625,1054309395191406250,2631646446917950000,991340333384670000,37248511309401600),
            (0,0):(47206878662109375,1027979758425781250,2574640823829587500,972823435530102000,36669176073223200),
            (1,1):(40531158447265625,885642887224609375,2234530752964265625,849253127791742250,32201214218339400)}
assert all(data[5][key]==g for key,g in expected.items())
for key in data[2]:
    polys = [fit(data[q][key][j] for q in range(2,29)) for j in range(5)]
    assert all([f.eval(q-2) for f in polys]==list(data[q][key]) for q in range(29,34))
    Delta = discr(polys)
    print("graphs (d,e)",key,"gamma degrees",[f.degree() for f in polys],
          "q=2 gamma",data[2][key],"Sturm",sturm(data[2][key]))
    for h in [0,3]:
        print("q>=",2+h,"(degree,negative terms,smallest nonzero coefficient,sign of constant) for g0,g4,27disc:",
              [(f.degree(),sum(1 for c in f.coeffs() if c<0),min(f.coeffs()),sp.sign(f.TC()))
               for f in [s.shift(h) for s in (polys[0],polys[-1],Delta)]],flush=True)
```
