```python
from functools import cache
from fractions import Fraction
from itertools import combinations, combinations_with_replacement
from math import comb, prod

@cache
def T(n,d):
    if n == 1:
        return (1,0,0,0)
    x = T(n,d-1) if d else (0,0,0,0)
    y = T(n-1,d)
    return tuple(x[h]+(n-1+d)*y[h]-(d*y[h-1] if h else 0) for h in range(4))

@cache
def jet(i,n,s):
    # [t^s] (1-t)^n sum_d t^d T_t(n,n+d) (n+d-d*t)^i.
    z = 0
    for d in range(s+1):
        for h in range(min(i,s-d)+1):
            q = comb(i,h)*(-d)**h*(n+d)**(i-h)
            for k in range(min(n,s-d-h)+1):
                z += q*(-1)**k*comb(n,k)*T(n,d)[s-d-h-k]
    return z

def det(M):
    A = [list(row) for row in M]
    sign = prev = 1
    for i in range(len(A)-1):
        p = next((p for p in range(i,len(A)) if A[p][i]), None)
        if p is None:
            return 0
        if p != i:
            A[i],A[p] = A[p],A[i]
            sign = -sign
        x = A[i][i]
        for j in range(i+1,len(A)):
            for k in range(i+1,len(A)):
                A[j][k] = (x*A[j][k]-A[j][i]*A[i][k])//prev
        prev = x
    return sign*A[-1][-1]

@cache
def shifts(r):
    out = []
    for inds in combinations_with_replacement(range(r),3):
        out.append(tuple(inds.count(i) for i in range(r)))
    return out

@cache
def e(n,k):
    if n > k: return 0
    if n == 1: return 1
    return e(n,k-1)+(k-1)*e(n-1,k-1)

def delta(K):
    return prod(b-a for a,b in combinations(K,2))

def groups(J):
    N = tuple(j+1 for j in J)
    r = len(N)
    g,top = {},{}
    for s in shifts(r):
        K0 = tuple(n+d for n,d in zip(N,s))
        K = tuple(sorted(K0))
        v = det([[jet(i,n,d) for n,d in zip(N,s)] for i in range(r)])
        g[K] = g.get(K,0)+v
        top[K] = top.get(K,0)+delta(K0)*prod(T(n,d)[0] for n,d in zip(N,s))
    for K,z in top.items():
        assert z == delta(K)*det([[e(n,k) for k in K] for n in N]) and z >= 0
    return g,top

@cache
def f(n):
    v = [1,0,0,0]
    for h in range(1,n+1):
        v = [(n+1-h)*x+(h*v[k-1] if k else 0) for k,x in enumerate(v)]
    return v

def original(J):
    @cache
    def minor(mask):
        if not mask: return (1,0,0,0)
        i = mask.bit_count()-1
        v = [0]*4
        for j,x in enumerate(J):
            if (mask>>j)&1:
                a,b = f(i+x),minor(mask^(1<<j))
                sign = (-1)**((mask>>(j+1)).bit_count())
                for k in range(4):
                    v[k] += sign*sum(a[h]*b[k-h] for h in range(k+1))
        return v
    return minor((1<<len(J))-1)[3]

def suffix(K):
    return tuple(sum(K[-i:]) for i in range(1,len(K)))

cases = [J for r in range(2,6) for J in combinations(range(12),r)
         if sum(J)+comb(r,2)>=6]
cases += [tuple(a+i for i in range(r)) for r in (3,5,7,9) for a in (0,5,20,60)
          if r>5 or a+r>12]
cases += [(0,1,2,3,20,21,22),(0,1,10,11,40,41),(8,9,64,72),(1,4,10,20,40)]
stats = [0]*7
examples = {}
worst = None
for J in cases:
    g,top = groups(J)
    c = sum(g.values())
    assert c == original(J)
    if c < 0:
        print("NEGATIVE VERIFIED",J,c)
        break
    r = len(J)
    sig = {K:suffix(K) for K in g}
    tails = {K:sum(v for M,v in g.items()
                   if all(a>=b for a,b in zip(sig[M],q))) for K,q in sig.items()}
    rights = {k:sum(v for M,v in g.items() if M[-1]>=k) for k in {K[-1] for K in g}}
    # The rightmost +3 cone is a single group. Can that group alone pay all deficits?
    credit = g[max(g,key=lambda K:K[::-1])]
    deficit = -sum(min(0,v) for v in g.values())
    failures = [any(v<0 for v in g.values()),
                any(v<0 for K,v in g.items() if len(set(K))==r),
                any(v<0 for K,v in g.items() if len(set(K))<r),
                min(tails.values())<0, min(rights.values())<0,
                credit<deficit, c==0]
    for i,fail in enumerate(failures):
        stats[i] += fail
        if fail and i not in examples:
            if i in (0,1,2):
                k = next(K for K,v in g.items() if v<0 and
                         (i==0 or (len(set(K))==r)==(i==1)))
                examples[i] = (J,k,top[k],g[k]-top[k],g[k],c)
            elif i==3:
                k = min(tails,key=tails.get)
                examples[i] = (J,k,tails[k],c)
            elif i==4:
                examples[i] = (J,rights,c)
            else:
                examples[i] = (J,credit,deficit,c)
    if deficit and credit>0:
        item = (Fraction(deficit,credit),J)
        if worst is None or item>worst: worst=item
    if J in ((2,3),(0,1,2),(0,1,2,3),(0,2,4)):
        print("J, (sorted padded endpoints, size-3 path weight, signed correction, net) and cubic:",
              J,[(K,top[K],g[K]-top[K],g[K]) for K in sorted(g)],c)
else:
    print("checked",len(cases),"negative full cubics: 0")
print("counts: negative group / negative distinct / negative collision / negative majorization upper cone / negative max-endpoint tail / rightmost credit insufficient / zero cubic:",stats)
print("first witnesses:",examples)
print("maximum deficit/rightmost credit:",worst)
```
