```python
# Count genuine isomorphism classes, including graphs with interchangeable
# FFqbG sides. Burnside on degree-constrained simple graphs needs no census file.
from functools import cache
from itertools import product
from math import gcd, comb, factorial
from collections import Counter
from pathlib import Path

src = r'''
from functools import cache
from itertools import product
from math import gcd, comb, factorial
from collections import Counter

@cache
def parts(n, hi):
    if not n:
        return ((),)
    return tuple((i,)+p for i in range(min(n,hi),0,-1)
                 for p in parts(n-i,i))

@cache
def types(n):
    def size(p):
        z=1
        for a,b in Counter(p).items():
            z *= a**b * factorial(b)
        return factorial(n)//z
    return tuple((p,size(p)) for p in parts(n,n))

# Q lists permutation cycles (cycle length, residual degree per vertex).
# Every pair of cycles has gcd(a,b) edge orbits; an orbit costs b/g
# at each vertex of the a-cycle and a/g at each vertex of the b-cycle.
@cache
def fixed(Q):
    if not Q: return 1
    if sum(a*d for a,d in Q)%2: return 0
    a,d=Q[-1]
    pool=Counter(Q[:-1])
    opts=[]
    for (b,e),m in pool.items():
        g=gcd(a,b)
        x,y=b//g,a//g
        lim=min(g,d//x,e//y)
        if lim:
            opts.append((b,e,m,g,x,y,lim))
    def take(i,left,mult):
        if left==0:
            rest=tuple(sorted(q for q,m in pool.items() if q[1]
                              for _ in range(m)))
            return mult*fixed(rest)
        if i==len(opts): return 0
        b,e,m,g,x,y,lim=opts[i]
        # Choose numbers of target cycles taking j edge orbits, j>=1.
        def assign(j,avail,h,budget,w):
            if j>lim:
                pool[b,e]-=h
                v=take(i+1,budget,w)
                pool[b,e]+=h
                return v
            ans=0
            key=(b,e-j*y)
            for k in range(min(avail,budget//(j*x))+1):
                pool[key]+=k
                ans+=assign(j+1,avail-k,h+k,budget-k*j*x,
                            w*comb(avail,k)*comb(g,j)**k)
                pool[key]-=k
            return ans
        return assign(1,m,0,left,mult)
    ans=0
    # Intra-cycle orbits have cost two, except the unique antipodal
    # matching on an even cycle. No loops or repeated edges are allowed.
    for h in range(1+(a%2==0)):
        for t in range(min((a-1)//2,(d-h)//2)+1):
            ans+=take(0,d-h-2*t,comb((a-1)//2,t))
    return ans

@cache
def allgraphs(V):
    if sum(V)%2: return 0
    k,*leaves=V
    den=1
    for v in V: den*=factorial(v)
    ans=0
    for terms in product(*(types(v) for v in V)):
        Q=[]; m=1
        for ix,(p,s) in enumerate(terms):
            Q.extend((a,1 if ix else 3) for a in p)
            m*=s
        ans+=m*fixed(tuple(sorted(Q)))
    assert ans%den==0
    return ans//den

# Ordinary multiset decomposition into connected components. L is the
# coefficient of the total-degree logarithmic derivative of allgraphs.
@cache
def L(V):
    ans=sum(V)*allgraphs(V)
    for W in product(*(range(v+1) for v in V)):
        if any(W) and W!=V:
            ans-=L(W)*allgraphs(tuple(v-w for v,w in zip(V,W)))
    return ans

@cache
def conn(V):
    g=gcd(*V)
    assert g>0
    s=L(V)
    for j in range(2,g+1):
        if g%j==0:
            W=tuple(v//j for v in V)
            s-=sum(W)*conn(W)
    assert s%sum(V)==0
    return s//sum(V)

def C(k,*groups):
    return conn((k,)+tuple(groups)+(0,)*(3-len(groups)))
'''
Path("census26_burnside.py").write_text(src)
exec(src)

def ff_count(n):
    # Contract marked seven-vertex bridge sides to leaves. Marking a
    # strict flag of nonempty subsets colours its successive increments.
    # At t<=3 the possible increment compositions are exactly these.
    # For each graph possessing FF sides, alternating flag-orbit counts
    # sum to 1: the full set of its sides is a fixed cone vertex.
    terms=[]
    for t,shapes in [
        (1,[(1,)]), (2,[(2,),(1,1)]),
        (3,[(3,),(1,2),(2,1),(1,1,1)])]:
        if n>=7*t:
            for shape in shapes:
                terms.append((shape, C(n-7*t,*shape)))
    return sum((-1)**(len(sh)-1)*v for sh,v in terms),terms

for n in range(8,27,2):
    total=C(n)
    ff,terms=ff_count(n)
    print("order/total/with FFqbG/without:",n,total,ff,total-ff,flush=True)
    if n==26:
        print("flag counts:",terms)
        assert total==2094480864
    if n==24: assert ff==83077
print("one-port shore counts:",[(s,C(s,1)) for s in range(5,22,2)])
s=C(13,1)
print("order 26 with a balanced bridge (necessarily unique):",s*(s+1)//2)
```
