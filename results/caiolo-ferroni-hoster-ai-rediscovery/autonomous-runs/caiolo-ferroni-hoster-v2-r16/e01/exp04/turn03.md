```python
from math import prod
from collections import Counter

# One parameterization for all admissible n,s, with no codimension cases:
# u=q^(n-7)-1, v=q^(n-s-1)-1, B=1+v.
# X=q^n=q^7(1+u), Y=q^s=q^6(1+u)/B. Clear B^6.
ranks = [[k+1 for k in range(6) if mask >> k & 1] for mask in range(64)]
stable = [m for m in range(32) if not m & (m << 1)]

def setup(q):
    D = [1]
    for k in range(1,7):
        D.append(D[-1]*(q**k-1))
    L = q**15 * D[6]
    data = []
    for r in ranks[1:]:
        i,m = r[0],r[-1]
        den = q**(m*(m-1)//2)*prod(D[b-a] for a,b in zip([0]+r,r))
        h,rem = divmod(L,den)
        assert rem == 0
        data.append((i,m,h))
    return L,data

def cubic(q,u,v,L,data):
    B = 1+v
    X,A = q**7*(1+u),q**6*(1+u)
    px,py = 1,1
    flags = {}
    for i in range(1,7):
        px *= X-q**(i-1)
        py *= A-B*q**(i-1)
        f = B**6*px - B**(6-i)*py
        for m in range(i,7):
            if m>i:
                f *= X-q**(m-1)
            flags[i,m] = f
    beta = [L*B**6] + [h*flags[i,m] for i,m,h in data]
    for k in range(6):
        for m in range(64):
            if m & (1<<k):
                beta[m] -= beta[m^(1<<k)]
    g = [0]*4
    for m in stable:
        g[m.bit_count()] += beta[63^m]
    return g

def diffs(a):
    while a:
        yield a[0]
        a = [tuple(y-x for x,y in zip(p,r)) for p,r in zip(a,a[1:])]

names = ["C(0)", "lead", "-27 C(-(q-1)/3)", "C(-q)",
         "-64 C(-(q-1)/4)", "-64 C(-(2q-1)/4)", "8 C(-q/2)",
         "64 C(-3q/4)"]

def tests(q,g):
    a,b,c,d = g
    def at(h,k):
        return ((d*h+c*k)*h+b*k*k)*h+a*k**3
    return (a,d,-at(1-q,3),at(-q,1),-at(1-q,4),
            -at(1-2*q,4),at(-q,2),at(-3*q,4))

def table(q):
    L,data = setup(q)
    slabs = [list(diffs([tests(q,cubic(q,u,v,L,data)) for u in range(7)]))
             for v in range(7)]
    return {(i,j):row for i in range(7)
            for j,row in enumerate(diffs([s[i] for s in slabs]))}

# In a flag ending at m, deg_q(L/den) <= 36-binomial(m,2)-m;
# the remaining m factors have degree <=7 each. Thus the cubic entries
# after substituting any of the test arguments have degree <=57+3=60.
# Both other degrees are <=6. All differences are exact integers.
tabs = [table(q) for q in range(2,63)]
totals = [Counter() for _ in names]
firstneg = [None]*len(names)
maxdeg = [-1]*len(names)
for i,j in tabs[0]:
    for k,row in enumerate(diffs([tab[i,j] for tab in tabs])):
        for t,x in enumerate(row):
            totals[t][(x>0)-(x<0)] += 1
            if x:
                maxdeg[t] = max(maxdeg[t],k)
            if x<0 and firstneg[t] is None:
                firstneg[t] = (k,i,j)
for t,name in enumerate(names):
    print(name, "positive/zero/negative", [totals[t][s] for s in (1,0,-1)],
          "first negative (q,u,v) difference orders", firstneg[t],
          "q degree",maxdeg[t],flush=True)

L,data = setup(2)
g = [x//L for x in cubic(2,0,0,L,data)]
print("q=2,n=7,s=6: cubic",g,"unscaled base tests",tests(2,g))
```
