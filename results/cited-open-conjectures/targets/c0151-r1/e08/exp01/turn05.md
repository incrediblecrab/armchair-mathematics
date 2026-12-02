```python
from fractions import Fraction as Q
from itertools import combinations
from functools import lru_cache

N = 14
pairs = list(combinations(range(N), 2))
def edge(i,j): return 3 <= (i-j)%N <= 11
def orbit(s):
    return {tuple(sorted((a+d*i)%N for i in s)) for a in range(N) for d in (-1,1)}

# Classify all heavy supports that can enter D/n^2 < 3/64, even for
# arbitrary rational heavy/light ratio. The core is 9-regular.
reps = set()
for k in range(1,N+1):
    for s in combinations(range(N),k):
        if 128*sum(edge(i,j) for i,j in combinations(s,2)) > 45*k*k:
            reps.add(min(orbit(s)))

# x = light/heavy. Every unnormalized quadratic below has degree <= 2.
arcs = []
for cuts in combinations(range(N),4):
    p = tuple(tuple((a+j)%N for j in range((b-a)%N))
              for a,b in zip(cuts,cuts[1:]+cuts[:1]))
    if max(map(len,p)) <= 5:
        arcs.append((cuts,p))

def test(s,p,right,pieces):
    heavy = set(s)
    heavy_counts = [sum(i in heavy for i in part) for part in p]
    if min(heavy_counts)==0: return False
    col = {v:a for a,part in enumerate(p) for v in part}
    I = [[0]*3 for a in range(4)]
    F = {(a,b):[0]*3 for a,b in combinations(range(4),2)}
    for i,j in pairs:
        a,b = sorted((col[i],col[j]))
        power = int(i not in heavy)+int(j not in heavy)
        if a==b and edge(i,j): I[a][power]+=1
        if a!=b and not edge(i,j): F[a,b][power]+=1
    if sum(z[0] for z in I): return False
    def sizes(x):
        return [v+(len(part)-v)*x for part,v in zip(p,heavy_counts)]
    def props(x):
        z=sizes(x)
        return [v/sum(z) for v in z]
    def S(q):
        return sum((v-Q(1,4))**2 for v in q)
    def val(z,x): return z[0]+x*(z[1]+x*z[2])
    for h in range(pieces):
        l,r = right*h/pieces,right*(h+1)/pieces
        u,v = props(l),props(r)
        # Normalized size vector lies on the segment between u and v.
        # rho/n >= 3/4 - S, and rho^2 <= (3/4)*(3*n^2/4 - n^2*S).
        rho0 = Q(3,4)-max(S(u),S(v))
        al = [min(a,b)/(Q(3,4)+min(a,b)) for a,b in zip(u,v)]
        ah = [max(a,b)/(rho0+max(a,b)) for a,b in zip(u,v)]
        den0 = 1-sum(a*a for a in ah)
        if den0<=0: return False
        ci = [2+4*(1-a)**2/den0 for a in al]
        cf = {(i,j):2-4*(1-ah[i])*(1-ah[j])/Q(3,4) for i,j in F}
        def excess(x):
            z=sizes(x)
            return (-Q(3,4)*sum((a-sum(z)/4)**2 for a in z)
                    +sum(c*val(f,x) for c,f in zip(ci,I))
                    +sum(cf[key]*val(f,x) for key,f in F.items()))
        # Exact degree-two Bernstein coefficients on [l,r].
        A,C=excess(l),excess(r)
        B=2*excess((l+r)/2)-(A+C)/2
        if max(A,B,C)>0: return False
    return True

for s in sorted(reps,key=lambda z:(len(z),z)):
    k=len(s)
    den=Q(2*sum(edge(i,j) for i,j in combinations(s,2)),k*k)
    def density(t):
        return Q(9,14)+Q(k*(t-1),14+k*(t-1))**2*(den-Q(9,14))
    t=2
    while density(t)<=Q(45,64): t+=1
    # Deliberately include t-1; this covers all real ratios in the gap.
    right=Q(1,t-1)
    result=None
    for pieces in (1,4,16):
        for cuts,p in arcs:
            if test(s,p,right,pieces):
                result=(cuts,pieces)
                break
        if result: break
    print("support, orbit, limiting density, cleared ratios >=, arc starts/subintervals:",
          s,len(orbit(s)),den,t-1,result)
```
