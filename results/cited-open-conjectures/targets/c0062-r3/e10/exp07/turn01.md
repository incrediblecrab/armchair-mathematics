```python
from functools import cache
from itertools import product
from math import comb

# A rational function is a dense integer numerator times prod_e (1-t^e)^f[e].
def factors(*items):
    out = {}
    for d, sign in items:
        for e, v in d.items():
            out[e] = out.get(e, 0) + sign*v
    return {e:v for e,v in out.items() if v}

def trim(p):
    while p and not p[-1]:
        p.pop()
    return p

def binmul(p, e):
    if not p:
        return []
    out = p + [0]*e
    for i, a in enumerate(p):
        out[i+e] -= a
    return out

def pmul(p, q):
    if not p or not q:
        return []
    if len(p) > len(q):
        p, q = q, p
    if len(p) == 1:
        return [p[0]*b for b in q]
    out = [0]*(len(p)+len(q)-1)
    for i, a in enumerate(p):
        if a:
            for j, b in enumerate(q):
                out[i+j] += a*b
    return out

def mul(A, B):
    return factors((A[0],1),(B[0],1)), pmul(A[1], B[1])

def add(terms):
    terms = [(d,p) for d,p in terms if p]
    if not terms:
        return {}, []
    keys = set().union(*(d for d,p in terms))
    base = {e:min(d.get(e,0) for d,p in terms) for e in keys}
    out = []
    for d,p in terms:
        for e,v in base.items():
            for _ in range(d.get(e,0)-v):
                p = binmul(p,e)
        if len(out) < len(p):
            out.extend([0]*(len(p)-len(out)))
        for i,a in enumerate(p):
            out[i] += a
    return {e:v for e,v in base.items() if v}, trim(out)

def polynomial(A):
    d,p = A
    p = p[:]
    if not p:
        return []
    for e,v in d.items():
        for _ in range(max(0,v)):
            p = binmul(p,e)
    for e,v in d.items():
        for _ in range(max(0,-v)):
            for i in range(e,len(p)):
                p[i] += p[i-e]
            assert len(p)>e and not any(p[-e:]), ("nonexact division",e)
            del p[-e:]
    return trim(p)

def shape(v):
    return tuple(i for i in v if i)

@cache
def psi(L, N, k):
    # Macdonald's monic horizontal-strip branching weight b_N/b_L on R minus C.
    # k=0 denotes the Hall--Littlewood q=0 specialization, not q=t^0.
    n = N + (0,)*(len(L)-len(N))
    assert len(n)==len(L) and all(L[i]>=n[i]>=(L+(0,))[i+1] for i in range(len(L)))
    changed_cols = {c for a,b in zip(L,n) for c in range(b+1,a+1)}
    d = {}
    def bump(e,s):
        d[e] = d.get(e,0)+s
    for i,(a,b) in enumerate(zip(L,n)):
        if a==b:
            continue
        for c in range(1,b+1):
            if c in changed_cols:
                continue
            for M,sgn in ((n,1),(L,-1)):
                arm = M[i]-c
                leg = sum(x>=c for x in M[i+1:])
                if k or arm==0:
                    bump(k*arm+leg+1,sgn)
                if k:
                    bump(k*(arm+1)+leg,-sgn)
    return {e:v for e,v in d.items() if v}

def normalized_hooks(L,k):
    d = {1:-sum(L)}
    for i,a in enumerate(L):
        for c in range(1,a+1):
            e = k*(a-c)+sum(x>=c for x in L[i+1:])+1
            d[e] = d.get(e,0)+1
    return {e:v for e,v in d.items() if v}, [1]

def kernel(i):
    # [z^i](1-z)/(1-tz), as in (4.1).
    return ({},[1]) if i==0 else ({1:1},[0]*(i-1)+[-1])

@cache
def two(L, target, k):
    a,b = target
    assert sum(L)==a+b
    terms = []
    for u in range(max(a,(L+(0,0))[1]), L[0]+1):
        d,p = kernel(u-a)
        terms.append((factors((d,1),(psi(L,shape((u,)),k),1)),p))
    return add(terms)

@cache
def skew_two(L, S, target, k):
    a,b = target
    assert sum(L)==sum(S)+a+b
    l = L+(0,)*(4-len(L))
    s = S+(0,)*(2-len(S))
    ranges = (range(max(l[1],s[0]),l[0]+1),
              range(max(l[2],s[1]),min(l[1],s[0])+1),
              range(l[3],min(l[2],s[1])+1))
    terms = []
    for u in product(*ranges):
        j = sum(u)-sum(S)-a
        if not 0<=j<=b:
            continue
        T = shape(u)
        d,p = kernel(j)
        terms.append((factors((d,1),(psi(L,T,k),1),(psi(T,S,k),1)),p))
    return add(terms)

def test(m,k):
    L = (4*m,2*m,2*m)
    A, B = (3*m,3*m-1), (m+1,m)
    row = (2*m,)
    hooks = normalized_hooks(L,k)
    split = add(mul(two(S,A,k),skew_two(L,S,B,k))
                for S in ((4*m-1,2*m),(4*m,2*m-1)))
    terms = [split]
    nonzero = []
    for G in ((3*m+1,3*m-1),(3*m,3*m)):
        upper = two(row,tuple(g-2*m for g in G),k)
        for j in range(m+1):
            tail = (2*m-j,j)
            N = shape(G+tail)
            coproduct = polynomial(skew_two(N,A,B,0))
            # Independent control: in (4.1) exactly one unit can cross
            # from the top pair to the bottom pair at this prefix deficit.
            assert coproduct == ([1,-1] if j in (m-1,m) else []), (m,N,coproduct)
            if coproduct:
                nonzero.append(N)
                # Equal-prefix product: the two normalized row hook products
                # times the rectangle hooks are exactly the hooks of L.
                terms.append(mul(mul(upper,two(row,tail,k)),({},[-v for v in coproduct])))
    c = polynomial(mul(hooks,add(terms)))
    U = k*sum(comb(a,2) for a in L)+sum(i*x for i,x in enumerate(A+B))
    support = [i for i,v in enumerate(c) if v]
    neg = [(i,v) for i,v in enumerate(c) if v<0]
    lo,hi = support[0],support[-1]
    print("m k",m,k,"corrections",len(nonzero),"support",lo,hi,"U",U,
          "gaps",hi-lo+1-len(support),"ends",c[lo],c[hi],
          "middle", (lo+hi)//2,c[(lo+hi)//2],
          "negatives",len(neg),neg[:2],flush=True)
    return c

results = {}
for m in range(2,7):
    for k in range(max(2,m-1),m+2):
        results[m,k] = test(m,k)
print("totals: polynomials, positive, zero through actual degree, negative",
      len(results), *(sum(sum(test_value(v) for v in p) for p in results.values())
                      for test_value in (lambda v:v>0,lambda v:v==0,lambda v:v<0)))
```
