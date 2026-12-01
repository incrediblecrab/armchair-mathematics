```python
from math import comb, factorial
from functools import cache
import sympy as sp

q, t = sp.symbols("q t")
samples = [2,3,4,5,7,8,9,11,13,16,17,19,23,25,27,29]

def interval(rank, lower):
    if rank == 0:
        return (1,), (1,)
    F, correction = [0]*(rank+1), [0]*(rank+1)
    for lower_rank, mult, f in lower:
        gap = rank-lower_rank
        assert gap > 0 and mult >= 0
        signed = (-1)**gap * mult
        for i, a in enumerate(f):
            v = signed*a
            correction[i+gap] += v
            for j in range(gap+1):
                F[i+j] -= v
    H = [a+b for a,b in zip(F,correction)]
    assert H[-1] == 0 and H[:-1] == H[-2::-1] and F == F[::-1]
    return tuple(F), tuple(H[:-1])

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)))
    assert all(v == sum(a*comb(d-2*j,i-j) for j,a in enumerate(g)
                        if j <= i <= d-j) for i,v in enumerate(h))
    return g

w_sizes = [0,1,2,3,4,6,12]
def wr(m):
    return min(m,6) if m != 6 else 5
def nested(m,k):
    return 132 if (m,k)==(12,6) else comb(m,k)

def compute(Q):
    @cache
    def gauss(d,k):
        if not 0 <= k <= d: return 0
        if k == 0 or k == d: return 1
        return gauss(d-1,k-1)+Q**k*gauss(d-1,k)

    @cache
    def subspaces(d,through):
        entries = []
        for k in range(d+1):
            yes = gauss(d-1,k-1) if through else 0
            no = gauss(d,k)-yes
            if no: entries.append((k,False,no))
            if yes and k != 1: entries.append((k,True,yes))
        return entries

    proper = {}
    for d in range(6):
        for through in ([False,True] if d>=2 else [False]):
            for m in range(12-d):
                lower = [(k+n, num*comb(m,n), proper[k,c,n])
                         for k,c,num in subspaces(d,through) for n in range(m+1)
                         if k+n < d+m]
                proper[d,through,m] = interval(d+m,lower)[0]

    full, w_only = {}, {}
    for m in w_sizes:
        lower = []
        for d,c,num in subspaces(6,True):
            if d == 6: continue
            for n in range(min(m,11-d)+1):
                count = comb(m,n)
                if (d,n)==(5,6):
                    count -= 132 if m==12 else int(m==6)
                if count:
                    lower.append((d+n,num*count,proper[d,c,n]))
        smaller = [k for k in w_sizes if k<m]
        lower.extend((6+wr(k),nested(m,k),full[k]) for k in smaller)
        full[m],h = interval(6+wr(m),lower)
        w_only[m],hw = interval(wr(m),[(wr(k),nested(m,k),w_only[k]) for k in smaller])
    assert gamma(hw) == [330,8977,12890]
    return gamma(h),h

def sturm_variations(P):
    S = P.sturm()
    signs = lambda v: [sp.sign(s.LC())*(-1)**s.degree() if v is None
                       else sp.sign(s.eval(v)) for s in S]
    def var(seq):
        seq = [a for a in seq if a]
        return sum(a!=b for a,b in zip(seq,seq[1:]))
    return var(signs(None)),var(signs(0)),var([sp.sign(s.LC()) for s in S])

rows = []
for Q in samples:
    g,h = compute(Q)
    rows.append(g)
    P = sp.Poly.from_list(g[::-1],t)
    if Q==2:
        print("q=2 gamma",g,"H*",h,"Sturm(-inf,0,+inf)",sturm_variations(P),flush=True)
    if P.count_roots(-sp.oo,0) != P.degree():
        print("exception",Q,"gamma",g,"H*",h,"squarefree factors",
              [(str(f.as_expr()),e,sturm_variations(f)) for f,e in P.sqf_list()[1]],flush=True)

C = sp.Matrix([[Q**j for j in range(16)] for Q in samples]).inv()*sp.Matrix(rows)
assert all(a.is_Integer for a in C)
cols = [[int(a) for a in C[:,k]] for k in range(6)]
print("gamma rows indexed by t degree; ascending q coefficients",cols,flush=True)
def horner(c,v):
    a=0
    for b in reversed(c): a=a*v+b
    return a
assert [horner(c,32) for c in cols] == compute(32)[0]

def shifted(c):
    return [sum(c[i]*comb(i,k)*2**(i-k) for i in range(k,len(c))) for k in range(len(c))]
print("shift q=2+z: (degree, constant, minimum coefficient up to degree) for each gamma")
for c in cols:
    sc = shifted(c)
    while sc and sc[-1]==0: sc.pop()
    print(len(sc)-1,sc[0],min(sc))

def disc(Q):
    return int(sp.Poly.from_list([horner(c,Q) for c in cols[::-1]],t).discriminant())

# The quintic discriminant has total coefficient degree 8, hence q-degree <=120.
D = 120
vs = [disc(z+2) for z in range(D+1)]
diffs, work = [], vs[:]
while work:
    diffs.append(work[0])
    work = [b-a for a,b in zip(work,work[1:])]
fac = factorial(D)
a,fall = [0]*(D+1),[1]
for j,b in enumerate(diffs):
    weight = b*(fac//factorial(j))
    for k,v in enumerate(fall): a[k] += v*weight
    fall = [v-j*w for v,w in zip([0]+fall,fall+[0])]
assert all(v%fac==0 for v in a)
a = [v//fac for v in a]
while a and a[-1]==0: a.pop()
assert horner(a,131-2)==disc(131)
print("disc(q=2+z): degree",len(a)-1,"negative coefficient indices",[i for i,v in enumerate(a) if v<0],
      "zeros",[i for i,v in enumerate(a) if not v],"min",min(a),"constant",a[0],"leading",a[-1],flush=True)
```
