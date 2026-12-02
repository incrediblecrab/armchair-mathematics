```python
from math import prod
from collections import Counter
import sympy as S

# Certify the symbolic identities used to compare incidence scores for all r,q.
p,R,z = S.symbols("p R z", positive=True)  # p=sqrt(q), R=q**r, z=q**a
q = p**2
K = (q*R-1)/(q-1)
theta = p*(R-1)/(q-1)
A = (q*R**2-1)/((R-1)*(q*R-1))
B = (p-1)*(R-1)/(p*R-1)
def E(z): return 1-A*(1-1/z)
def O(z): return 1-A*(B+(1-1/z)/p)
ce,co = (z-1)/(q-1),(q*z-1)/(q-1)
res = {
    "u0": E(1)-1,
    "u1": O(1)-theta/K,
    "even recurrence": theta*E(z)-ce*O(z/q)-(K-ce)*O(z),
    "odd recurrence": theta*O(z)-co*E(z)-(K-co)*E(q*z),
    "even-to-odd drop": (E(z)-O(z))/A -
        (p-1)/p*((R-1)+(p-1)*(R-z))/(z*(p*R-1)),
    "odd-to-even drop": (O(z)-E(q*z))/A -
        (p-1)/p*((p-1)/(p*R-1)+1/(p*z)),
    "even endpoint": E(R)+(R-1)/(R*(q*R-1)),
    "odd endpoint": O(R)+1/(p*R),
}
res = {k:S.factor(v) for k,v in res.items()}
assert all(v==0 for v in res.values())
print("incidence identities, all residuals:",res)

# Within each parity, 1-u is proportional to C+D*(1-q^(-a)),
# C>=0, D>0. For a>=1 the next/current ratio is <=(a+1)/a
# because the geometric increments decrease. Check the strict score margin.
w=S.symbols("w",nonnegative=True)
a=w+1
for parity in (0,1):
    margin=S.expand(a*(2*a+parity+2)**2-(a+1)*(2*a+parity)**2)
    print("parity",parity,"strict numerator margin, w=a-1:",margin)
    assert all(c>0 for c in S.Poly(margin,w).all_coeffs())

def gauss(n,j,q):
    if not 0<=j<=n: return 0
    return prod(q**(n-i)-1 for i in range(j))//prod(q**(i+1)-1 for i in range(j))

def common_counts(q,r,s):
    n=2*r+2
    c=[(q**((h+1)//2)-1)//(q-1) for h in range(n)]
    b=[c[-1]-v for v in c]
    def tm(v):
        return [(c[h]*v[h-1] if h else 0)+(b[h]*v[h+1] if h+1<n else 0) for h in range(n)]
    old=[int(h==s) for h in range(n)]
    v=tm(old)
    for h in range(1,s):
        u=[x-b[h-1]*y for x,y in zip(tm(v),old)]
        assert all(x%c[h+1]==0 for x in u)
        old,v=v,[x//c[h+1] for x in u]
    return v

stats=Counter()
for q in (2,3,4,5,8,9,16,25):
    for r in range(1,16):
        for t in range(1,r+1):
            s=2*t+1
            v=common_counts(q,r,s)
            for a in range(r+1):
                # For two r-spaces U,V at parent distance 2a, choose
                # A<=U,B'<=V of dimension r-t with A and B' meeting U cap V
                # in the same c-space. Their sum has dimension m.
                c=min(r-a,r-t)
                m=2*(r-t)-c
                e=r+1-m
                if a>s:
                    assert e<0 and v[2*a]==0
                    continue
                # In ambient/(A+B'), the images of U,V both have dimension t
                # and admit a common complement. Any e-space in that complement
                # lifts to an (r+1)-space meeting U,V in precisely A,B'.
                assert 0<=e<=2*r+1-m-t
                lb=gauss(2*r+1-m-t,e,q)
                assert v[2*a]>=lb>0
                stats["positive two-step layers checked"]+=1
            if r>=s:
                far=gauss(s,t+1,q)**2
                near_lb=gauss(r-1,r-t,q)*gauss(r,t+1,q)*q**((t+1)**2)
                min_lb=gauss(s-1,t+1,q)*gauss(s,t+1,q)*q**((t+1)**2)
                assert gauss(s,t+1,q)*(q**t-1)==gauss(s-1,t+1,q)*(q**s-1)
                assert q**((t+1)**2)>q**s>(q**s-1)//(q**t-1)
                assert v[2]>=near_lb>=min_lb>far==v[2*s]
                stats["excluded by strict c2 mismatch"]+=1
            else:
                assert all(v[2*a]>0 for a in range(1,r+1))
                stats["diameter at most 3"]+=1
print("geometric bound checks against exact v_s(T):",dict(stats))
```
