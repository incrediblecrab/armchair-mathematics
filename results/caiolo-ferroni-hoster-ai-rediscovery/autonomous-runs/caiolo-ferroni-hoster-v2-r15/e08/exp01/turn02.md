```python
from math import comb, gcd
from functools import cache, reduce
from fractions import Fraction

# Try to remove the upper bound on n. Write h=c+1+s and n-h=r-c+b.
# Each scaled outer-hull vertex is a polynomial in s,b of total degree
# at most 2r-2. Test the signs of its bivariate Newton coefficients.
@cache
def term(k, aug, p):
    m = k if aug else k-1
    f = [(-1)**(k+1+j)*comb(m-j,j) for j in range(m//2+1)]
    out = [0]*(len(f)+len(p)-1)
    for i,a in enumerate(f):
        for j,v in enumerate(p):
            out[i+j] += a*v
    return tuple(out)

def acc(out,p,m):
    for j,v in enumerate(p):
        out[j] += m*v

@cache
def B(q):
    if q==0:
        return (1,)
    out = [0]*(q//2+1)
    for i in range(q):
        acc(out,term(q-i,True,B(i)),comb(q,i))
    return tuple(out)

@cache
def U(r,n):
    out = [0]*((r+1)//2)
    for q in range(r):
        acc(out,term(r-q,False,B(q)),comb(n,q))
    return tuple(out)

@cache
def Sat(c,h,b):
    q = c+b
    out = [0]*(q//2+1)
    for i in range(c):
        for j in range(b+1):
            acc(out,term(q-i-j,True,B(i+j)),comb(h,i)*comb(b,j))
    for j in range(b):
        acc(out,term(b-j,True,Sat(c,h,j)),comb(b,j))
    return tuple(out)

@cache
def row(r,c,h,b):
    out = [0]*((r+1)//2)
    acc(out,term(r-c-b,False,Sat(c,h,b)),1)
    for i in range(c,min(h,r-b-1)+1):
        acc(out,term(r-i-b,False,B(i+b)),-comb(h,i))
    return tuple(out)

def vertex(r,c,s,b):
    h = c+1+s
    o = r-c+b
    n = h+o
    N = comb(n,r-1)
    m = sum(comb(h,i)*comb(o,r-1-i) for i in range(c,r))
    out = [m*x for x in U(r,n)]
    for j in range(r-c):
        acc(out,row(r,c,h,j),N*comb(o,j))
    return tuple(out)

def diff(a,b):
    return tuple(x-y for x,y in zip(a,b))

def differences(xs):
    while xs:
        yield xs[0]
        xs = [diff(y,x) for x,y in zip(xs,xs[1:])]

def coeffs(r,c):
    D = 2*r-2
    table = [list(differences([vertex(r,c,s,b) for b in range(D+1-s)]))
             for s in range(D+1)]
    ans = {(i,j):p for j in range(D+1) for i,p in enumerate(
        differences([table[s][j] for s in range(D+1-j)])) if any(p)}
    # Reconstruct outside the interpolation grid.
    for s,b in ((D+7,2),(D+4,D+5),(1,D+11)):
        y = [0]*((r+1)//2)
        for (i,j),p in ans.items():
            acc(y,p,comb(s,i)*comb(b,j))
        assert tuple(y)==vertex(r,c,s,b)
    return ans

def prim(p):
    g = reduce(gcd,p,0)
    return tuple(v//g for v in p)

def testval(p,cut):
    a,b = cut.numerator,cut.denominator
    y,k = p[-1],1
    for v in reversed(p[:-1]):
        k *= b
        y = a*y+k*v
    return y

def tryrank(r,guesses):
    d = (r-1)//2
    allw = {}
    base = set()
    nonzero = 0
    def record(p,key,strict):
        nonlocal nonzero
        nonzero += 1
        z = prim(p)
        allw.setdefault(z,key)
        if strict:
            base.add(z)
    for j,p in enumerate(differences([U(r,n) for n in range(r+1,2*r+1)])):
        if any(p):
            record(p,("uniform",j),j==0)
    for c in range(1,r):
        for (i,j),p in coeffs(r,c).items():
            record(p,(c,i,j),i==j==0)
    def badend(k):
        return [(key,p[k]) for p,key in allw.items() if p[k]<int(p in base)]
    def badcut(u,i):
        sg = (-1)**(d-i-1)
        return sum(sg*testval(p,u)<int(p in base) for p in allw)
    print("RANK",r,"nonzero Newton vectors",nonzero,"primitive",len(allw),
          "constant/leading failures",[(len(q),q[:1]) for q in (badend(0),badend(-1))],
          flush=True)
    found = []
    for i,g in enumerate(map(Fraction,guesses)):
        misses = badcut(g,i)
        if misses==0:
            found.append(str(g))
            continue
        # Probe both sides before declaring that this sufficient test failed.
        best = (misses,g)
        for k in range(1,33):
            for ratio in (Fraction(32+k,32),Fraction(32,32+k)):
                t = g*ratio
                if found and found[-1] is not None and Fraction(found[-1])>=t:
                    continue
                count = badcut(t,i)
                if count<best[0]:
                    best = count,t
            if best[0]==0:
                break
        found.append(str(best[1]) if best[0]==0 else None)
        if best[0]:
            print("  unresolved cut",i,"fewest failed coefficients",best,flush=True)
    print("  exact common cuts on full quadrant",found,
          "ALL n>=r+1 CERTIFIED",all(found) and not badend(0) and not badend(-1),
          flush=True)

assert U(3,4)==(3,5)
tryrank(9,["-9/4","-1/5","-1/32"])
tryrank(11,["-17/5","-3/8","-1/15","-1/128"])
tryrank(13,["-19/4","-4/7","-1/8","-1/32","-1/341"])
```
