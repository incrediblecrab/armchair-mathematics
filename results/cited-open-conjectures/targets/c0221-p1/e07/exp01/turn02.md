```python
from functools import lru_cache
from collections import defaultdict
from fractions import Fraction
from math import gcd, lcm, prod
from time import monotonic

@lru_cache(None)
def triples(k):
    return tuple((i,j,k-i-j) for i in range(k+1) for j in range(k-i+1))

def add(x,y):
    return tuple(a+b for a,b in zip(x,y))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

@lru_cache(None)
def states(d):
    ans = []
    for k in range(4,sum(d)-3,5):
        for u in triples(k):
            e = sub(d,u)
            if min(e)<0:
                continue
            for t in range(1,sum(e)-2,5):
                for a in triples(t):
                    b = sub(e,a)
                    if min(b)>=0 and sum(b)%5==3:
                        ans.append((a,b,u))
    return tuple(ans)

def recurrences(d,k):
    for delta in triples(k):
        e = sub(d,delta)
        if min(e)<0:
            continue
        for a,b,u in states(e):
            yield ((sum(a),sum(b),sum(u)),
                   ((add(a,delta),b,u),(a,add(b,delta),u),(a,b,add(u,delta))))

def axpy(v,w,c):
    for j,x in w.items():
        a = v.get(j,0)+c*x
        if a:
            v[j] = a
        else:
            v.pop(j,None)
    return v

def primitive(v):
    if v:
        g = gcd(*v.values())
        if v[max(v)]<0:
            g = -g
        if g!=1:
            v = {j:x//g for j,x in v.items()}
    return v

def insert(piv,v):
    v = primitive(v)
    while v:
        j = max(v)
        if j not in piv:
            piv[j] = v
            return
        w = piv[j]
        a,b = v[j],w[j]
        g = gcd(a,b)
        if b!=g:
            v = {i:x*(b//g) for i,x in v.items()}
        v = primitive(axpy(v,w,-(a//g)))

def intkernel(piv,n):
    free = sorted(set(range(n))-piv.keys())
    H = [[] for _ in range(n)]
    for f in free:
        z = [Fraction(int(i==f)) for i in range(n)]
        for i,v in sorted(piv.items()):
            z[i] = -sum((a*z[j] for j,a in v.items() if j!=i),Fraction(0))/v[i]
        scale = lcm(*(x.denominator for x in z))
        for i,x in enumerate(z):
            H[i].append(int(x*scale))
    return H,len(free)

def test(d):
    start = monotonic()
    src = states(d)
    base = sorted(s for s in src if sum(s[2])==4)
    ix = {s:i for i,s in enumerate(base)}

    # For source block indices b_j=(|s_j|-r_j)/5, rescale the unknown
    # to H(s)=F(b)c(s), F(b)=prod_j prod_{i=0}^{b_j-1}(1+q(r_j+5i)).
    # Order-five equations are now constant. Reconstruct in steps of five.
    rep = {}
    for s in src:
        a,b,u = s
        if s in ix:
            rep[s] = {ix[s]:1}
        else:
            v = next(t for t in triples(sum(u)-5) if min(sub(u,t))>=0)
            h = sub(u,v)
            rep[s] = axpy(axpy({},rep[add(a,h),b,v],-1),rep[a,add(b,h),v],-1)
    eq = set()
    for _,parents in recurrences(d,5):
        v = {}
        for s in parents:
            axpy(v,rep[s],1)
        if v:
            eq.add(tuple(sorted(primitive(v).items())))
    piv = {}
    for row in sorted(eq,key=lambda a:(len(a),a[-1][0],a)):
        insert(piv,dict(row))
    H,t = intkernel(piv,len(base))
    lift = {s:tuple(sum(x*H[j][i] for j,x in v.items()) for i in range(t))
            for s,v in rep.items()}
    assert all(not any(map(sum,zip(*(lift[s] for s in parents))))
               for _,parents in recurrences(d,5))
    print("degree",d,"base",len(base),"exact order-5 nullity",t,
          "seconds",round(monotonic()-start,2),flush=True)

    # For fixed deletion order and residual totals, all rows use the same
    # three rational weights. Compress their concatenated triples over Q.
    groups = defaultdict(dict)
    for k in range(10,sum(d)-7,5):
        for h,parents in recurrences(d,k):
            v = {j*t+i:x for j,s in enumerate(parents)
                 for i,x in enumerate(lift[s]) if x}
            insert(groups[k,h],v)
    print(" ranks of concatenated row triples",
          [(k,h,len(p)) for (k,h),p in sorted(groups.items())],flush=True)

    def compressed_rank(q):
        piv = {}
        for (k,h),P in sorted(groups.items()):
            den = [prod(1+(hj+5*i)*q for i in range(1,k//5)) for hj in h]
            w = [den[(j+1)%3]*den[(j+2)%3] for j in range(3)]
            for row in P.values():
                v = {}
                for col,x in row.items():
                    j,i = divmod(col,t)
                    v[i] = v.get(i,0)+w[j]*x
                insert(piv,{i:x for i,x in v.items() if x})
        return len(piv)

    r = compressed_rank(0)
    # After clearing denominators the degree of a size-k row is <=2(k/5-1).
    # Thus B bounds the degree of every (r+1)-minor over Q.
    rowdegrees = sorted((2*(k//5-1) for (k,h),P in groups.items()
                         for _ in P),reverse=True)
    B = sum(rowdegrees[:r+1])
    print(" classical compressed rank",r,"nullity",t-r,
          "minor degree bound",B,flush=True)
    if r==t or len(rowdegrees)<=r:
        print(" formal rank forced by matrix dimensions",r,flush=True)
    elif B<=400:
        ranks = [compressed_rank(q) for q in range(B+1)]
        print(" exact Q ranks at q=0,...,",B,":",sorted(set(ranks)),
              "first rank gain",next(((q,v) for q,v in enumerate(ranks) if v>r),None),
              "seconds",round(monotonic()-start,2),flush=True)

for d in [(6,6,6),(8,6,4),(9,8,6),(11,7,5)]:
    test(d)
```
