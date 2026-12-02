```python
from math import gcd, factorial
from itertools import accumulate
from collections import Counter
from functools import lru_cache
from time import monotonic
import sympy as S

start = monotonic()
N = 30
x = S.symbols("x")
C = [[[int(u == v == 0) for v in range(N)] for u in range(N)]]
for a in range(1, N+1):
    cols, out = [0]*N, []
    for row in C[-1]:
        left, line = 0, []
        for v,c in enumerate(row):
            line.append(c + left + cols[v])
            cols[v] += c
            left += c
        out.append(line)
    C.append(out)

def level(n):
    base = list(accumulate(C[n][m][m] for m in range(n)))
    cuts = [[0]*n for _ in range(n)]
    for a in range(2,n):
        A,B = C[a],C[n-a]
        diff = [0]*(n+1)
        for m in range(1,n):
            for u in range(m//2+1,m+1):
                for v in range(m-u+1,u+1):
                    w = A[u][v]*B[m-u][m-v]*(1 if u==v else 2)
                    diff[m] += w
                    diff[min(n,u+v)] -= w
        cuts[a] = list(accumulate(diff))[:n]
    return base,cuts

def transform(vals):
    d = len(vals)-1
    row, term, coeff = vals[:], [1], [0]*(d+1)
    scale = 2**d * factorial(d)
    for k in range(d+1):
        for j,c in enumerate(term):
            coeff[j] += scale*row[0]*c
        if k<d:
            term = [p-(2*k+1)*q for p,q in zip([0]+term,term+[0])]
            row = [v-u for u,v in zip(row,row[1:])]
            scale //= 2*(k+1)
    assert not any(coeff[(d+1)%2::2])
    return tuple((-1)**j*coeff[d-2*j] for j in range(d//2+1))

def parts(n,cap):
    if n==0:
        yield ()
    for a in range(min(n,cap),0,-1):
        for rest in parts(n-a,a):
            yield (a,)+rest

def primitive(v):
    h = gcd(*v)
    return tuple(c//h for c in v)

def strict(p,q,d):
    while d>1:
        a,b = p[0],q[0]
        g = gcd(a,b)
        a,b = a//g,b//g
        r = [a*(q[j] if j<len(q) else 0)-b*p[j] for j in range(1,len(p))]
        if r[0]<=0:
            return False
        p,q,d = q,primitive(r),d-1
    return True

def variations(signs):
    a = [z for z in signs if z]
    return sum(u!=v for u,v in zip(a,a[1:]))

@lru_cache(maxsize=10000)
def sturm(v,d):
    # x^(d mod 2) F(x^2): one positive F-root gives two real x-roots.
    F = S.Poly.from_list(v,x,domain=S.QQ)
    zeros = d%2
    while F.TC()==0:
        F = F.exquo(S.Poly(x,x,domain=S.QQ))
        zeros += 2
    count, data = zeros, []
    for f,k in F.sqf_list()[1]:
        chain = f.sturm()
        lo = tuple(int(S.sign(h.TC())) for h in chain)
        hi = tuple(int(S.sign(h.LC())) for h in chain)
        count += 2*k*(variations(lo)-variations(hi))
        data.append((k,lo,hi))
    return count,zeros,data

def full(v,d):
    return S.Poly.from_dict({(d-2*j,):c for j,c in enumerate(v)},x,domain=S.ZZ)

def certificate(P,Q):
    W = P.diff()*Q-P*Q.diff()
    for den in range(1,17):
        for num in range(0,(2*P.degree()+1)*den+1):
            if gcd(num,den)!=1:
                continue
            z = S.Rational(num,den)
            val = W.eval(z)
            if val<0:
                return z,val
    # W is even with positive leading coefficient. Isolate all its real
    # roots and sample every negative-sign interval, including narrow ones.
    W = W.to_field()
    for bits in (16,64,256):
        boxes = W.intervals(eps=S.Rational(1,2**bits))
        for ((_,b),_),((c,_),_) in zip(boxes,boxes[1:]):
            if b<c:
                z=(b+c)/2
                if W.eval(z)<0:
                    return z,W.eval(z)
    return None

prev = {(1,):(1,)}
total = 0
for n in range(2,N+1):
    d=n-1
    base,cuts=level(n)
    b,cs=transform(base),[transform(row) for row in cuts]
    current={}
    stats=Counter()
    for part in parts(n,n-1):
        if monotonic()-start>250:
            print("time stop; completed through",n-1,"partial n",n,
                  "pairs at this level",len(current),dict(stats),flush=True)
            raise SystemExit
        m=[(a,k) for a,k in Counter(part).items() if a>1]
        p=primitive([v-sum(k*cs[a][j] for a,k in m) for j,v in enumerate(b)])
        child=tuple(sorted(((part[0]-1,) if part[0]>1 else ())+part[1:],reverse=True))
        q=prev[child]
        current[part]=p
        if strict(p,q,d):
            stats["strict"]+=1
            continue
        sp,sq=sturm(p,d),sturm(q,d-1)
        if sp[0]<d or sq[0]<d-1:
            stats["parent off" if sp[0]<d else "only child off"]+=1
            if part==(3,3,3,3):
                print("Independent positive-square-root Sturm certificate for",part,
                      "P:",sp,"Q:",sq,flush=True)
            continue
        P,Q=full(p,d),full(q,d-1)
        G=P.gcd(Q)
        if G.degree():
            A,B=P.exquo(G),Q.exquo(G)
            av=tuple(int(A.nth(i)) for i in range(A.degree(),-1,-2))
            bv=tuple(int(B.nth(i)) for i in range(B.degree(),-1,-2))
            if strict(av,bv,A.degree()):
                stats["weak"]+=1
                continue
        stats["on-line but not interlacing"]+=1
        if stats["on-line but not interlacing"]<=2:
            vals=[v-sum(k*cuts[a][j] for a,k in m) for j,v in enumerate(base)]
            print("TARGET PAIR:",part,child,"H parent samples:",vals,
                  "primitive descending parity coefficients in x=2t:",p,q,
                  "Sturm data (real count, zero multiplicity, (factor mult, signs at 0, signs at +inf)):",
                  sp,sq,"(x, W(x)):",certificate(P,Q),flush=True)
    total+=len(current)
    print("n",n,"cumulative pairs",total,dict(stats),flush=True)
    if stats["on-line but not interlacing"]:
        break
    prev=current
```
