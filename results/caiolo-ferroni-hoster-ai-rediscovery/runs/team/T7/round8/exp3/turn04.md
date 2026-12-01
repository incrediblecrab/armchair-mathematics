```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

K = 12
rank = {1:1, 2:2, 3:2, 5:2, 8:3}
sub = {1:{1:1}, **{z:{1:z,z:1} for z in (2,3,5)},
       8:{1:8,2:12,3:2,5:1,8:1}}
U = [[(-1)**i*comb(n-i,i) for i in range(n//2+1)] for n in range(K+4)]
t = sp.Symbol("t")

def addprod(dst, f, u, w):
    for i,a in enumerate(f):
        for j,b in enumerate(u):
            dst[i+j] += w*a*b

@cache
def raw(q):
    B = [[0]*(K+1) for _ in range(K+1)]
    B[0][0] = 1
    for d in range(1,K+1):
        for c in range(d+1):
            B[d][c] = q**c*B[d-1][c] + (B[d-1][c-1] if c else 0)
    pure = [[1]]
    for n in range(1,K+1):
        f = [0]*(1+n//2)
        for c in range(n):
            addprod(f,pure[c],U[n-c],(-1)**(n-c+1)*B[n][c])
        pure.append(f)
    aug,base = {},{}
    for d in range(K+1):
        for T in (1,2,3,5,8):
            n = d+rank[T]
            f = [a*(-1)**(n+1) for a in U[n]]
            p = [a*(-1)**(n+1) for a in U[n-1]]
            for S,m in sub[T].items():
                for c in range(d+1):
                    gap = n-c-rank[S]
                    if not gap:
                        continue
                    w = (-1)**(gap+1)*m*B[d][c]*q**((d-c)*rank[S])
                    addprod(f,aug[S,c],U[gap],w)
                    if T==8:
                        addprod(p,aug[S,c],U[gap-1],w)
            aug[T,d] = f
            if T==8:
                base[d] = p
    out = {}
    for k in (10,11,12):
        for h in range(k+1):
            g = [0]*(1+(k+2)//2)
            for c in range(h+1):
                addprod(g,pure[c],base[k-c],B[h][c])
            out[k,h] = tuple(g)
    return out

@cache
def isol(q,k,h):
    g = raw(q)[k,h]
    p = sp.Poly.from_list(g[::-1],t,domain=sp.ZZ).primitive()[1]
    roots = p.intervals(eps=sp.Rational(1,10**11))
    assert len(roots)==len(g)-1 and all(m==1 for ab,m in roots)
    def rat(x):
        return Fraction(int(x.p),int(x.q))
    return [(rat(a),rat(b)) for (a,b),m in roots]

def scaled(q,k,h,s):
    return tuple(a*(q-s)**j for j,a in enumerate(raw(q)[k,h]))

def differences(col):
    first = []
    while col:
        first.append(col[0])
        col = [b-a for a,b in zip(col,col[1:])]
    return first

@cache
def newton(k,h,L,s):
    D = comb(k+3,2)+(k+2)//2
    vals = [scaled(q,k,h,s) for q in range(L,L+D+1)]
    cols = [differences(list(col)) for col in zip(*vals)]
    assert tuple(sum(a*comb(1009-L,i) for i,a in enumerate(col)) for col in cols) == scaled(1009,k,h,s)
    rows = [r for r in zip(*cols) if any(r)]
    assert rows[0][0]>0 and rows[0][-1]>0 and all(min(r[0],r[-1])>=0 for r in rows)
    return rows

@cache
def records(group,L,R,s):
    families = [newton(k,h,L,s) if R is None else
                [scaled(q,k,h,s) for q in range(L,R+1)]
                for k in group for h in range(k+1)]
    strict = [rows[0] for rows in families] if R is None else [r for rows in families for r in rows]
    weak = [r for rows in families for r in rows] if R is None else []
    quick = [rows[-1] for rows in families]
    return strict,weak,quick

def try_cut(group,L,R,j,s):
    m = (group[0]+2)//2
    samples = [(q,k,h) for q in (L,R if R is not None else 1009)
               for k in group for h in (0,k)]
    lo = max(isol(q,k,h)[j][1]/(q-s) for q,k,h in samples)
    hi = min(isol(q,k,h)[j+1][0]/(q-s) for q,k,h in samples)
    if lo>=hi:
        return None
    strict, weak, screen = records(group,L,R,s)
    screen = screen[:]
    for b in range(1,81):
        aa = list(range(lo.numerator*b//lo.denominator+1,
                        -((-hi.numerator*b)//hi.denominator)))
        aa.sort(key=lambda a:abs(Fraction(a,b)-(lo+hi)/2))
        for a in aa:
            v = Fraction(a,b)
            if v.denominator!=b:
                continue
            w = [(-1)**(m-1-j)*a**i*b**(m-i) for i in range(m+1)]
            def value(r):
                return sum(x*y for x,y in zip(r,w))
            if any(value(r)<0 for r in screen):
                continue
            if any(value(r)<=0 for r in strict):
                continue
            bad = next((r for r in weak if value(r)<0),None)
            if bad is not None:
                screen.append(bad)
                continue
            return (s,v,min(value(r) for r in (weak or strict)))
    return None

@cache
def certify(group,L,R):
    m = (group[0]+2)//2
    cuts = []
    for j in range(m-1):
        for s in (0,1,2,-1,3,-2,4,-3):
            c = try_cut(group,L,R,j,s)
            if c is not None:
                cuts.append(c)
                break
        else:
            return None
    # The cuts v*(q-s) must stay strictly ordered on the entire q-range.
    for (s,v,_),(z,w,_) in zip(cuts,cuts[1:]):
        if not (v*(L-s)<w*(L-z) and
                (v<=w if R is None else v*(R-s)<w*(R-z))):
            return None
    return cuts

def show(group,L,R,cuts):
    print("k",group,"q interval",(L,R),"cuts (s,v) meaning t=(q-s)*v",
          [(s,str(v)) for s,v,_ in cuts],
          "min signed integer per cut",[n for _,_,n in cuts],flush=True)

def solve(group):
    c = certify(group,5,None)
    if c is not None:
        show(group,5,None,c)
        return True
    for split in (8,12,17,25,41):
        tail = certify(group,split,None)
        if tail is None:
            continue
        head = certify(group,5,split-1)
        if head is not None:
            show(group,5,split-1,head)
            show(group,split,None,tail)
            return True
        if split>=12:
            c1,c2 = certify(group,5,8),certify(group,9,split-1)
            if c1 is not None and c2 is not None:
                show(group,5,8,c1)
                show(group,9,split-1,c2)
                show(group,split,None,tail)
                return True
    return False

for group in ((10,11),(12,)):
    if not solve(group):
        if len(group)>1:
            for k in group:
                if not solve((k,)):
                    print("unresolved beyond prescribed fields",k,flush=True)
        else:
            print("unresolved beyond prescribed fields",group,flush=True)
```
