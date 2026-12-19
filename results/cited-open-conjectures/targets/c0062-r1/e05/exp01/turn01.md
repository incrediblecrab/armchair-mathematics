```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product, accumulate
from math import prod

# Dense Z[t] polynomials, lowest degree first. All divisions check the remainder.
def trim(a):
    while a and not a[-1]:
        a.pop()
    return tuple(a)

def addto(a, b, sign=1):
    if len(a) < len(b):
        a.extend([0] * (len(b) - len(a)))
    for i, x in enumerate(b):
        a[i] += sign*x

def times_bin(a, r):
    if not a:
        return ()
    b = list(a) + [0]*r
    for i, x in enumerate(a):
        b[i+r] -= x
    return tuple(b)

def over_bin(a, r):
    if not a:
        return ()
    b = list(a)
    assert len(b) > r
    for i in range(r, len(b)):
        b[i] += b[i-r]
    assert not any(b[-r:]), ("inexact division", r)
    return tuple(b[:-r])

def mul(a, b):
    if not a or not b:
        return ()
    c = [0]*(len(a)+len(b)-1)
    for i, x in enumerate(b):
        if x:
            for j, y in enumerate(a):
                c[i+j] += x*y
    return tuple(c)

@cache
def cols(s):
    return tuple(sum(v > j for v in s) for j in range(s[0] if s else 0))

@cache
def dominates(s, u):
    return (sum(s) == sum(u) and len(s) <= len(u)
            and all(a >= b for a,b in zip(accumulate(s), accumulate(u))))

@cache
def strips(s, d):
    lowers = s[1:] + (0,)
    return tuple(tuple(v for v in u if v)
                 for u in product(*(range(y,x+1) for x,y in zip(s,lowers)))
                 if sum(s)-sum(u) == d)

@cache
def Fexp(s, k):
    e = Counter({1:-sum(s)})
    for i, row in enumerate(s):
        for j in range(row):
            e[k*(row-1-j)+cols(s)[j]-i] += 1
    return e

@cache
def F(s, k):
    p = (1,)
    e = Fexp(s,k)
    for r, v in e.items():
        for _ in range(v):
            p = times_bin(p,r)
    for r, v in e.items():
        for _ in range(-v):
            p = over_bin(p,r)
    return p

@cache
def edge(s, u, k):
    # k>0: (F_s/F_u) psi_{s/u}; k=0: unnormalized HL psi_{s/u}.
    e = Fexp(s,k).copy() if k else Counter()
    if k:
        e.subtract(Fexp(u,k))
    for i, row in enumerate(u):
        if s[i] == row:
            continue
        for j in range(row):
            if cols(s)[j] != cols(u)[j]:
                continue
            # This cell belongs to the changed rows but not the changed columns.
            leg = cols(u)[j]-1-i
            if k:
                for width, sign in ((row,1),(s[i],-1)):
                    arm = width-1-j
                    e[k*arm+leg+1] += sign
                    e[k*(arm+1)+leg] -= sign
            elif j == row-1:
                e[leg+1] += 1
    return {r:v for r,v in e.items() if v}

@cache
def mon(s, tau, k):
    if not dominates(s,tau):
        return ()
    if s == tau:
        return F(s,k) if k else (1,)
    prefix = tau[:-1]
    terms = []
    den = Counter()
    for u in strips(s,tau[-1]):
        if not dominates(u,prefix):
            continue
        p = mon(u,prefix,k)
        w = edge(s,u,k)
        terms.append((p,w))
        for r,v in w.items():
            den[r] = max(den[r],-v)
    ans = []
    for p,w in terms:
        for r in den:
            for _ in range(den[r]+w.get(r,0)):
                p = times_bin(p,r)
        addto(ans,p)
    ans = trim(ans)
    for r,v in den.items():
        for _ in range(v):
            ans = over_bin(ans,r)
    return ans

def parts(n, cap, length):
    if n == 0:
        yield ()
    elif length:
        for v in range(min(n,cap),0,-1):
            if n-v <= v*(length-1):
                for rest in parts(n-v,v,length-1):
                    yield (v,)+rest

@cache
def principal_m(u):
    # m_u(1,2,...,2^{len(u)-1}); u includes any zero padding.
    if not u:
        return 1
    return sum(principal_m(u[:i]+u[i+1:]) << ((len(u)-1)*v)
               for i,v in enumerate(u) if i == 0 or u[i-1] != v)

def at2(p):
    a = 0
    for c in reversed(p):
        a = 2*a+c
    return a

def nstat(s):
    return sum(i*v for i,v in enumerate(s))

stats = defaultdict(Counter)
negative = []
for m in (5,6):
    stair = tuple(range(m,0,-1))
    sources = [stair] + [stair[:i]+(stair[i]+1,)+stair[i+1:] for i in range(m)] + [stair+(1,)]
    for s in sources:
        targets = sorted((u for u in parts(sum(s),s[0],6) if dominates(s,u)), reverse=True)
        priority = set()
        for u in targets:
            deficits = [sum(s[:i])-sum(u[:i]) for i in range(1,len(u))]
            if deficits and min(deficits)>0 and max(deficits)>=2:
                priority.add(u)
        print("source",s,"eligible incl diagonal",len(targets),"priority",len(priority),flush=True)
        for k in (2,3,4):
            row = {}
            principal = 0
            for u in targets:
                p = mon(s,u,k)
                principal += at2(p)*principal_m(u+(0,)*(6-len(u)))
                a = list(p)
                for v, av in row.items():
                    if dominates(v,u):
                        addto(a,mul(av,mon(v,u,0)),-1)
                a = row[u] = trim(a)
                assert 3 <= len(u) <= 6 and u[0] >= 3
                tier = "diagonal" if u == s else "priority" if u in priority else "other-strict"
                rec = stats[k,tier]
                rec["polynomials"] += 1
                rec["positive"] += sum(x>0 for x in a)
                rec["zero"] += a.count(0)
                rec["negative"] += sum(x<0 for x in a)
                rec["empty"] += not a
                lo = next((i for i,x in enumerate(a) if x),len(a))
                rec["internal-zeros"] += a[lo:].count(0)
                rec["not-monic-at-D"] += not (a and a[-1]==1 and len(a)-1==k*nstat(cols(s))+nstat(u))
                for d,x in enumerate(a):
                    if x<0 and len(negative)<10:
                        negative.append((s,u,k,d,x))
                if (s,u) in [
                    ((5,4,3,2,1),(3,3,3,2,2,2)),
                    ((7,5,4,3,2,1),(4,4,4,4,3,3)),
                ]:
                    mid = (lo+len(a)-1)//2
                    print("spot",s,u,k,"support endpoints",lo,len(a)-1,
                          "middle d,c",mid,a[mid],"A(1)",sum(a),flush=True)
            # Independent verification of the full monomial row by paper §2.6:
            # use six variables, t=2 and u=t^6 in the specialization formula.
            expected = prod(2**(6+k*j)-2**i for i,r in enumerate(s) for j in range(r))
            assert principal == expected, ("principal specialization",s,k)
for group, rec in sorted(stats.items()):
    print(group,dict(rec))
print("first negative candidates:",negative)
```
