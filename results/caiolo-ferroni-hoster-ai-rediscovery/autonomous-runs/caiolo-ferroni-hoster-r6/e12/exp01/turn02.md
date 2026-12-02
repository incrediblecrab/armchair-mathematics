```python
from math import comb, factorial
from functools import cache
from itertools import combinations
from collections import Counter
import sympy as sp
import time

z = sp.Symbol("z")

def separators(r):
    h = r-2
    A, B = [1], [1]+[0]*h
    for m in range(1,h+1):
        A = [(k+1)*(A[k] if k<len(A) else 0)+(m-k)*(A[k-1] if k else 0)
             for k in range(m)]
        for k,v in enumerate(A):
            B[k+1] += comb(h,m)*v
    G = []
    for k in range(h//2+1):
        G.append(B[k])
        for i in range(h-2*k+1):
            B[k+i] -= G[-1]*comb(h-2*k,i)
    assert not any(B)
    S = sp.Poly.from_list([(-1)**k*v for k,v in enumerate(G)][::-1],z)
    prec = r+45
    den = 1<<prec
    roots = S.intervals(eps=sp.Rational(1,den))
    assert len(roots)==S.degree() and all(a>0 and mult==1 for (a,b),mult in roots)
    return [(int(sp.floor(a*den)),int(sp.ceiling(b*den)),prec)
            for (a,b),mult in roots[:(r-1)//2-1]]

def shapes(s,width):
    layer = {(): ((1,), (0,))}
    for pos in range(1,s+1):
        nxt = {}
        for key,(D,A) in layer.items():
            for e in range(3-len(key)):
                newkey = key+(pos,)*e
                if pos==s and len(newkey)!=2:
                    continue
                k = e+1
                if pos==1:
                    nxt[newkey] = ((factorial(k),)+(0,)*e,(0,)*k)
                    continue
                h = len(D)
                tail, pref = sum(D)+sum(A), 0
                nd, na = [], []
                for i in range(h+1):
                    ways = (1 if e==0 else (h+1-i)*2 if e==1 else
                            (h+2-i)*(h+1-i)*3)
                    nd.append(tail*ways)
                    na.append((pref*ways)<<width)
                    if i<h:
                        tail -= D[i]+A[i]
                        pref += D[i]
                nxt[newkey] = (nd+[0]*e, na+[0]*e)
        layer = nxt
    out = {}
    for key,(D,A) in layer.items():
        tail,acc = sum(D)+sum(A),0
        row = []
        for v,w in zip(D,A):
            acc += tail
            row.append(acc)
            tail -= v+w
        out[key] = row
    return out

@cache
def parts(n,lo=1):
    if not n:
        return ((),)
    return tuple((a,)+p for a in range(lo,n+1) for p in parts(n-a,a))

def run(r):
    s,n,d = r-1,r+1,(r-1)//2
    width = ((n+1)*factorial(n)).bit_length()+1
    mask = (1<<width)-1
    keys = [(h,k) for k in range(1,s+1) for h in range(1,k+1)]
    P = shapes(s,width)
    assert set(keys)==set(P)
    rows = []
    scale = width+45
    for j,(lo,hi,prec) in enumerate(separators(r),1):
        row = []
        for i in range(d+1):
            # Lower bound for 2**scale * (-1)**(i+j) * z_j**i.
            val = lo**i if (i+j)%2==0 else -hi**i
            row.append((val<<scale)//(1<<(prec*i)))
        rows.append(row)

    f = [factorial(i) for i in range(n+1)]
    types = [(L,p) for L in range(n-1) for p in parts(n-L)
             if len(p)>=2 and not(len(p)==2 and p[0]==1)]
    num_raw = num_tail = num_basis = num_type = 0
    worst_raw = first_tail = first_basis = None
    for u in range(n):
        co = []
        for key in keys:
            v = P[key][u]
            C = [(v>>(width*i))&mask for i in range(d+1)]
            assert v>>((d+1)*width)==0 and C[0]>0 and C[-1]>0
            co.append(C)
        for j,row in enumerate(rows,1):
            vals = [sum(a*b for a,b in zip(C,row)) for C in co]
            raw = sum(v<=0 for v in vals)
            num_raw += raw
            if not raw:
                continue
            if worst_raw is None:
                t = next(i for i,v in enumerate(vals) if v<=0)
                worst_raw = (u,j,keys[t])
            V = dict(zip(keys,vals))
            # Every triple weight is increasing in k. Every pair weight is
            # a product of nonnegative increasing functions of h and k.
            triple = 0
            doubles = [0]*(s+1)
            misses = 0
            for k in range(s,0,-1):
                triple += V[k,k]
                if triple<=0:
                    misses += 1
                    if first_tail is None:
                        first_tail = (u,j,"triple",k)
                strip = 0
                for h in range(k-1,0,-1):
                    strip += V[h,k]
                    doubles[h] += strip
                    if doubles[h]<=0:
                        misses += 1
                        if first_tail is None:
                            first_tail = (u,j,"pair",h,k)
            num_tail += misses
            if not misses:
                continue

            # Exact binomial weight factors, omitting positive factorials.
            T = [sum(comb(k-1,p)*V[k,k] for k in range(p+1,s+1))
                 for p in range(s)]
            U = {}
            for b in range(2,n-1):
                strip = {k:sum(comb(h-1,b-2)*V[h,k] for h in range(b-1,k))
                         for k in range(b,s+1)}
                for a in range(2,n-b+1):
                    U[a,b] = sum(comb(k-b,a-2)*strip[k]
                                 for k in range(a+b-2,s+1))
            weak = sum(v<=0 for v in T)+sum(v<=0 for v in U.values())
            num_basis += weak
            if not weak:
                continue
            if first_basis is None:
                first_basis = (u,j,next((("triple",p) for p,v in enumerate(T) if v<=0),
                                        next((("pair",ab) for ab,v in U.items() if v<=0),None)))
            for L,p in types:
                tr = sum(a*b*c for a,b,c in combinations(p,3))
                value = tr*f[n-L-3]*T[n-L-3] if tr else 0
                for a,count in Counter(p).items():
                    b = n-L-a
                    if a>=2 and b>=2:
                        value += count*comb(a,2)*comb(b,2)*f[a-2]*f[b-2]*U[a,b]
                if value<=0:
                    num_type += 1
                    if num_type<=3:
                        print("UNCERTIFIED TYPE (not a counterexample)",r,L,p,u,j,flush=True)
    print("r types type-prefixes certified-sign-targets; nonpositive lower bounds "
          "(raw, upper-tail, binomial, type); first raw/tail/basis:",
          r,len(types),len(types)*n,len(types)*n*len(rows),
          (num_raw,num_tail,num_basis,num_type),worst_raw,first_tail,first_basis,flush=True)
    return num_type

start = time.monotonic()
for r in range(11,46):
    before = time.monotonic()
    fail = run(r)
    dt = time.monotonic()-before
    if fail or time.monotonic()-start+1.7*dt>240:
        break
```
