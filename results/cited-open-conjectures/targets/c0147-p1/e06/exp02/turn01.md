```python
from functools import cache
from itertools import permutations

# Polynomials in ascending degree; [] represents zero.
def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def add(p, q, sign=1):
    a = p + [0] * max(0, len(q)-len(p))
    for j, v in enumerate(q):
        a[j] += sign*v
    return trim(a)

def mul(p, q):
    if not p or not q:
        return []
    a = [0]*(len(p)+len(q)-1)
    for i, u in enumerate(p):
        if u:
            for j, v in enumerate(q):
                a[i+j] += u*v
    return trim(a)

def shift(p, s):
    return [0]*s+p if p else []

def binmul(p, s):
    return add(p, shift(p,s), -1)

def bindiv(p, s):
    if not p:
        return []
    a = p.copy()
    for j in range(s,len(a)):
        a[j] += a[j-s]
    assert len(a)>s and not any(a[-s:]), ("nonexact division by 1-q^s", s)
    return trim(a[:-s])

def qprod(p, factors):
    for s in factors:
        if s != 1:
            p = bindiv(binmul(p,s),1)
    return p

def qdiv(p, factors):
    for s in factors:
        if s != 1:
            p = bindiv(binmul(p,1),s)
    return p

def bins(p, exps):
    for e in exps:
        p = binmul(p,e)
    return p

def term(s,*factors):
    return shift(qprod([1],factors),s)

def hookexps(A,b,k,dual):
    out = []
    for row,w in enumerate((A,b)):
        for j in range(1,w+1):
            arm, leg = w-j, int(row==0 and j<=b)
            out.append(arm+1+k*leg if dual else arm+k*(leg+1))
    return out

@cache
def g(m,k):
    # h_m[1+q+...+q^(k-1)] by adding the last letter.
    if m<0: return []
    if m==0 or k==1: return [1]
    return add(g(m,k-1),shift(g(m-1,k),k-1))

@cache
def hz(m,k,d):
    return mul(g(d,k),g(m-d,k))

def schur_z(lam,k,b):
    # Jacobi-Trudi, retaining z^0 through z^b only.
    S = [[] for _ in range(b+1)]
    for perm in permutations(range(3)):
        sign = (-1)**sum(perm[i]>perm[j] for i in range(3) for j in range(i+1,3))
        rows = [lam[i]-i+perm[i] for i in range(3)]
        if min(rows)<0: continue
        v = [[1]]+[[] for _ in range(b)]
        for m in rows:
            w = [[] for _ in range(b+1)]
            for j,p in enumerate(v):
                for d in range(min(m,b-j)+1):
                    w[j+d] = add(w[j+d],mul(p,hz(m,k,d)))
            v = w
        S = [add(p,q,sign) for p,q in zip(S,v)]
    return S

def extract(r,b,k):
    A,lam = 3*r+1,(2*r+1,r+1,b-1)
    n = A+b
    R = schur_z(lam,k,b)
    denom = []
    # [z^(i+d)]P_(n-i,i)(1,z) = g(d,k) g(m-d,k)/g(m,k), m=n-2i.
    # Clear one common row denominator before subtracting the pivot.
    for i in range(b):
        m = n-2*i
        rowden = [m+k-1-u for u in range(b-i)]
        for j in range(i+1,b+1):
            d = j-i
            sub = bins(mul(R[i],g(d,k)),[m-u for u in range(d)]+rowden[d:])
            R[j] = add(bins(R[j],rowden),sub,-1)
        denom.extend(rowden)
    p = qprod(R[b],hookexps(A,b,k,True))
    for e in denom:
        p = bindiv(p,e)
    return p

def complemented_logged(r,k):
    A,oldb = 3*r+1,3*r-1
    if k==2:
        p = qdiv(qprod(term(r,r+1,3*r+3,2,2),hookexps(A,oldb,k,True)),[5])
    else:
        X = add(term(1,2,r+1,2*r+2,3*r),
                qprod(add(term(r,2*r,2*r+2),term(2*r+1,r,r)),[4]))
        Y = add(term(3*r+2,2,2,3,r+1,2*r+1),
                qprod(add(term(1,2,r,2*r+1),term(r+2,r-1)),[3*r+2,3*r+6]))
        p = add(shift(qprod(X,[r+1,3*r+6]),r),shift(qprod(Y,[4,r]),r-1))
        p = qdiv(qprod(p,hookexps(A,oldb,3,False)),[4,3*r,3*r+1,3*r+2,3*r+6])
    return qdiv(p,[a+2*k for a in range(2,3*r-1)])

stats = {}
for b in (2,3,4):
    for k in (range(2,4) if b==2 else range(2,9)):
        data = []
        neg = pos = zeros = gaps = dips = 0
        for r in (range(3,21) if b==2 else range(3,11)):
            p = extract(r,b,k)
            if b==2:
                assert p == complemented_logged(r,k), ("complement mismatch",r,k)
            D = sum(e-1 for e in hookexps(3*r+1,b,k,False))
            assert len(p)<=D+1
            v = p+[0]*(D+1-len(p))
            assert v == v[::-1], ("reciprocity",r,b,k)
            neg += sum(x<0 for x in v)
            pos += sum(x>0 for x in v)
            zeros += v.count(0)
            if any(x<0 for x in v):
                d = next(i for i,x in enumerate(v) if x<0)
                print("NEGATIVE r,b,k,d,value",r,b,k,d,v[d],flush=True)
            if p:
                lo = next(i for i,x in enumerate(p) if x)
                gaps += p[lo:].count(0)
                dips += sum(v[j]<v[j-1] for j in range(1,D//2+1))
                data.append((lo,p[lo]))
                if r==3 and k in (2,3):
                    print("example (r,b,k)",(r,b,k),"D",D,"support endpoints",(lo,len(p)-1),
                          "first six",p[lo:lo+6],"center",v[D//2],flush=True)
            else:
                data.append(None)
        stats[b,k] = (len(data),pos,zeros,neg,gaps,dips)
        print("b,k",b,k,"(cases,+,0,-,internal zeros,midpoint dips)",stats[b,k],
              "leading (degree,coefficient) by r",data,flush=True)
print("TOTAL",tuple(map(sum,zip(*stats.values()))))
```
