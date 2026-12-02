```python
from collections import defaultdict
from functools import cache
from itertools import accumulate
from fractions import Fraction
from math import comb, factorial
import sympy as sp

@cache
def gb(q,n,k):
    if not 0 <= k <= n:
        return 0
    if k in (0,n):
        return 1
    return gb(q,n-1,k-1)+q**k*gb(q,n-1,k)

def generic_flags(q,k):
    Y = sorted(((j,b,c) for j in range(3) for b in range(3)
                for c in range(min(k,3-j-b)+1)),key=sum)
    F = defaultdict(int)
    def visit(s,flag,n):
        F[flag] += n
        j,b,c = s
        for J,B,C in Y:
            if J>=j and B>=b and C>=c and J+B+C>j+b+c:
                visit((J,B,C),flag+((J+B+C,J),),
                      n*gb(q,2-j,J-j)*gb(q,2-b,B-b)*comb(k-c,C-c))
    visit((0,0,0),(),1)
    return F

def graph_flags(q,d,e):
    # For nongenerator projective lines count their exact generator
    # incidence masks, separately for those through the graph intersection.
    generators = [1,2,12 if d else 4,12 if d else 8]
    def masks(through):
        M = [0]*16
        for m in reversed(range(16)):
            h = m.bit_count()
            if through:
                n = (q*q+q+1,q+1,1)[(m&3).bit_count()]
            elif h==0:
                n = (q*q+1)*(q*q+q+1)
            elif h==1:
                n = 1+q*(q+1)**2
            elif h==2:
                n = 2*q*q+q+1 if d and m==12 else (q+1)**2
            elif h==3:
                n = 2*q+1 if d and (m&12)==12 else q+1
            else:
                n = e
            n -= sum((g&m)==m and (not through or i>=2) for i,g in enumerate(generators))
            M[m] = n-sum(M[v] for v in range(m+1,16) if v&m==m)
        return M
    total = masks(False)
    at = masks(True) if d else [0]*16
    lines = [(2,q+1,q+1,0,1),(0,q+1,0,0,3)]
    for m in range(16):
        for hit,N in [(0,total[m]-at[m]),(1,at[m])]:
            n = m.bit_count()-hit
            if n>=2 and N:
                lines.append((m&1,n,m&1,(q+1-(3 if d else 4)) if m==15 else 0,N))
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
        return [1]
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
    return list(accumulate(diff[:D]))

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

# Each column generates G_i(z,k) in z=q-2 and ordinary powers of k.
# Use 6G for generic and G for the four graph cases.
F = {}
v = [[gamma(q,generic_flags(q,k)) for q in range(2,25)] for k in range(4)]
assert v[0][0] == [4194304,196387840,1194104416,1281099816,129198240]
F["generic"] = []
for r in range(5):
    qpol = [fit([6*row[r] for row in rows]) for rows in v]
    F["generic"].append(list(zip(*(fit(col) for col in zip(*qpol)))))
for key in [(0,0),(0,1),(0,2),(1,1)]:
    rows = [gamma(q,graph_flags(q,*key)) for q in range(2,29)]
    F[key] = [[fit([row[r] for row in rows])] for r in range(5)]
    if key==(0,2):
        assert rows[3][0]==48160552978515625

# Evaluate b^4 G(-a/b), or b^4 G(-aq/b); test coefficient signs
# after the shift to the whole orthant.  Seek three ordered separators.
@cache
def scaled(key,scale):
    polys = F[key]
    out = []
    for r,P in enumerate(polys):
        h = r if scale else 0
        mult = [comb(h,i)*2**(h-i) for i in range(h+1)]
        out.append([[sum(row[s-i]*c for i,c in enumerate(mult) if 0<=s-i<len(row))
                     for s in range(len(row)+4)] for row in P])
    return out

@cache
def cert(key,v,scale,sign):
    P = scaled(key,scale)
    a,b = v.numerator,v.denominator
    mult = [sign*(-a)**i*b**(4-i) for i in range(5)]
    minc,nnz = None,0
    for j in range(len(P[0])):
        for h in range(len(P[0][j])):
            c = sum(m*P[r][j][h] for r,m in enumerate(mult))
            if c<0 or (not c and j==h==0):
                return None
            if c:
                minc = c if minc is None else min(minc,c)
                nnz += 1
    return nnz,minc

grid = sorted({Fraction(n,2**e) for e in range(9) for n in range(1,3*2**e+1)},
              key=lambda a:(a.denominator,a.numerator))
for keys in [list(F),["generic"],[key for key in F if key!="generic"]]:
    picked = []
    for sign,scale in [(-1,False),(1,False),(-1,True)]:
        prev = picked[-1] if picked else 0
        for v in grid:
            if v*(2 if scale else 1)>prev and all(cert(k,v,scale,sign) for k in keys):
                picked.append(v)
                break
        else:
            break
    print("families",keys,"successive separators (last times q)",picked,flush=True)
    for key in keys:
        print(key,[(str(v),cert(key,v,s,sg)) for v,s,sg in
                   zip(picked,[False,False,True],[-1,1,-1])],flush=True)

t = sp.symbols("t")
for key in F:
    if key=="generic":
        continue
    lc = []
    for P in F[key]:
        v = P[0]
        i = max(i for i,c in enumerate(v) if c)
        lc.append((i,v[i]))
    print("graphs",key,"leading (q-degree,coeff)",lc)
    for a in [0,1]:
        m = max(d+a*i for i,(d,c) in enumerate(lc))
        coeff = [(i,c) for i,(d,c) in enumerate(lc) if d+a*i==m]
        face = sp.Poly(sum(c*t**(i-coeff[0][0]) for i,c in coeff),t)
        print("scale q^",a,"face",sp.factor(face.as_expr()),
              "negative roots",face.count_roots(-sp.oo,0),flush=True)
```
