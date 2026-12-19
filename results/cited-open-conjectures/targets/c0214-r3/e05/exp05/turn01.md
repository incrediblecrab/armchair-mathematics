```python
from fractions import Fraction as R
from itertools import combinations
from math import comb, factorial
from functools import cache

def strict_chains(top, targets, starts):
    h = len(top)
    def states(p=()):
        i = len(p)
        if i == h:
            yield p
            return
        cap = min(top[i], max(0, p[-1]-1)) if i else top[0]
        for x in range(cap+1):
            yield from states(p+(x,))
    shapes = list(states())
    ix = {s:j for j,s in enumerate(shapes)}
    def index(s):
        return ix[s+(0,)*(h-len(s))]
    edges = [[] for _ in top]
    for j,s in enumerate(shapes):
        for i,x in enumerate(s):
            if not x:
                break
            if i+1 == h or s[i+1] == 0 or x-1 > s[i+1]:
                edges[i].append((j, ix[s[:i]+(x-1,)+s[i+1:]]))
    result = {}
    endpoints = [index(s) for s in targets]
    for mu in starts:
        v = [0]*len(ix)
        v[index(mu)] = 1
        cs = [[v[j]] for j in endpoints]
        ds = [sum(s)-sum(mu) for s in targets]
        for k in range(1, max(ds)+1):
            w = v.copy()
            # Each weak inclusion grows rows from top to bottom in exactly one way.
            for row in edges:
                for j,i in row:
                    w[j] += w[i]
            v = [a-b for a,b in zip(w,v)]
            for c,j,d in zip(cs,endpoints,ds):
                if k <= d:
                    c.append(v[j])
        for s,c in zip(targets,cs):
            result[mu,s] = c
    return result

@cache
def falling(k):
    if k == 0:
        return (1,)
    p = falling(k-1)
    return tuple(a-(k-1)*b for a,b in zip((0,)+p,p+(0,)))

def monomials(c):
    d = len(c)-1
    den = factorial(d)
    p = [0]*(d+1)
    for k,x in enumerate(c):
        m = x*(den//factorial(k))
        for j,y in enumerate(falling(k)):
            p[j] += m*y
    return p,den

def deriv(p,den,x):
    val = 0
    for i in range(len(p)-1,0,-1):
        val = val*x+i*p[i]
    return R(val,den)

@cache
def H(k):
    return H(k-1)+R(1,k) if k else R(0)

def test(top, targets, rectangular):
    F,Q,G = (3,), (2,1), ()
    C = strict_chains(top, targets, [F,Q] if rectangular else [F,Q,G])
    linear = []
    signs = [0,0,0]  # negative, zero, positive (positive-degree terms only)
    gaps = []
    for s in targets:
        cf,cq = C[F,s],C[Q,s]
        p,den = monomials(cf)
        assert p[0] == 0 and sum(p) == den
        for a in p[1:]:
            signs[1+(a>0)-(a<0)] += 1
        L = R(p[1],den)
        aux = sum((-1)**(k-1)*H(k)*cq[k] for k in range(1,len(cq)))
        if rectangular:
            n = s[0]+1
            u,v = (n+1)//2,n//2
            # At -1,-2,-3 the product (6.7) has multiple roots.
            threshold = R(factorial(u-1)*factorial(v-1),factorial(n-1))
        else:
            pg,dg = monomials(C[G,s])
            threshold = sum((-1)**r*comb(3,r)*deriv(pg,dg,-r) for r in range(4))
        assert L == threshold-aux, (s,L,threshold,aux)
        linear.append((L,s,threshold,aux))
        if threshold:
            gaps.append((aux/threshold,s))
        if rectangular:
            print("n",n,"degree",len(cf)-1,"threshold",threshold,
                  "Q'(-1)",aux,"[t]F",L,flush=True)
        if any(a<0 for a in p):
            j = next(i for i,a in enumerate(p) if a<0)
            print("COUNTEREXAMPLE",s,F,"degree",j,"coefficient",R(p[j],den),
                  "strict_chains",cf,flush=True)
        if rectangular and n==12:
            print("seed F(2), F(3):",2+cf[2],3+3*cf[2]+cf[3],
                  "; C_k from (2,1), k=1..33:",cq[1:],flush=True)
    print("shapes",len(targets),"coefficient signs (-,0,+)",signs,
          "\nminimum ([t]F,lambda,threshold,Q'(-1))",min(linear),
          "\nmaximum (Q'(-1)/threshold,lambda)",max(gaps),flush=True)

def staircase(n):
    return tuple(range(n-1,0,-2))

test(staircase(12),[staircase(12)],True)
test(staircase(19),[staircase(n) for n in range(13,20)],True)
asym = [(a,b,c,6,4,1) for c,b,a in combinations(range(8,19),3)]
test((18,17,16,6,4,1),asym,False)
```
