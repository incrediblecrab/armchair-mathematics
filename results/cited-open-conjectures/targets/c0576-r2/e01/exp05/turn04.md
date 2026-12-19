```python
from itertools import combinations
from functools import lru_cache
from collections import Counter
import sympy as S

E = 127
def mask(s): return sum(1 << (int(i)-1) for i in s)
T = list(map(mask, ("123","145","167","246","257","347","356")))
U = [E ^ x for x in T]
P = T+U
points = [1<<i for i in range(7)]
L = [i|j for i,j in combinations(points,2)]
F = [0]+points+L+P+[E]
sub = lambda x,y: x&y==x
color = [next(i for i,t in enumerate(T) if sub(l,t)) for l in L]
LP = [[i for i,p in enumerate(P) if sub(l,p)] for l in L]
def C2(x): return x*(x-1)/2
def C3(x): return x*(x-1)*(x-2)/6
def invariants(a,cs,b):
    a = S.sympify(a)
    cs,b = list(map(S.sympify,cs)),list(map(S.sympify,b))
    V,Q = a**3-sum(x**3 for x in b), C3(a-1)-sum(C3(x) for x in b)
    for c,pp in zip(cs,LP):
        d = a-sum(b[j] for j in pp)
        V -= 3*c*c*d+4*c**3
        Q -= C2(c)*(d+3)+4*C3(c)
    return S.expand(V),S.expand(Q)

# Look for a whole ray of sharp examples, with the priority order fixed
# exactly as posed. Check the two generators using only integer arithmetic.
@lru_cache(None)
def compositions(total,n):
    if n==1: return ((total,),)
    return tuple((i,)+tail for i in range(total+1) for tail in compositions(total-i,n-1))
def certify(a,cs,b):
    h = dict(zip(F,[0]+[0]*7+cs+b+[a]))
    counts=Counter()
    for A in F:
        for B in F:
            if A==B or not sub(A,B): continue
            pp=[p for p in points if p&(B^A)]
            mid=[G for G in F if G not in (A,B) and sub(A,G) and sub(G,B)]
            demands=[([i for i,p in enumerate(pp) if p&G],h[G]-h[A]) for G in mid]
            for den in (1,2,3,4,6):
                found = next((w for w in compositions(den*(h[B]-h[A]),len(pp))
                              if all(sum(w[i] for i in idx)>=den*d for idx,d in demands)),None)
                if found is not None:
                    assert sum(found)==den*(h[B]-h[A])
                    counts[den]+=1
                    break
            else:
                print("no nonnegative witness on",A,B,flush=True)
                return False
    return dict(counts)

def family(s):
    return 2*s+1,[s if i==0 else 0 for i in color],[2*s,1,0,1,0,0,0]+[0]+[s]*6
step=(2,[int(i==0) for i in color],[2]+[0]*7+[1]*6)
for n in (1,2):
    ex=family(n)
    print("base",n,"(V,Q)",invariants(*ex),"interval certificates by denominator",certify(*ex))
print("step (V,Q)",invariants(*step),"interval certificates by denominator",certify(*step))
s=S.symbols("s", integer=True, positive=True)
a,cs,b=family(s)
priority = b[0]+b[1]+b[3]+b[2]-cs[L.index(mask("24"))]-cs[L.index(mask("16"))]
print("family (V,Q)",invariants(a,cs,b),"priority RHS - a",S.expand(priority-a))
print("actual displacements",S.expand(family(s+1)[0]-a)==step[0],
      [S.expand(x-y) for x,y in zip(family(s+1)[1],cs)]==step[1],
      [S.expand(x-y) for x,y in zip(family(s+1)[2],b)]==step[2])

# Unbounded check, not restricted to the displayed ray. Suppose b_H=a-k.
# For L not contained in H and J meeting H in at most one point, c_L,b_J<=k
# (use [0,E] if disjoint, [p,E] if meeting in p; residual weights >=0).
# For L in H the two other planes through L have weights c+u,c+v:
# u,v>=0 by [0,J], u+v<=k by [L,E]. Group all their terms with that line.
c,k,u,v=S.symbols("c k u v", integer=True, nonnegative=True)
d=k-2*c-u-v
groupQ=-C3(c+u)-C3(c+v)-C2(c)*(d+3)-4*C3(c)
groupV=-(c+u)**3-(c+v)**3-3*c*c*d-4*c**3
print("Q group identity remainder",S.expand(groupQ -
      ((1-k)*C2(c)-c*(C2(u)+C2(v))-C3(u)-C3(v))))
print("incident (Q,V) at k=0",tuple(S.factor(x.subs({k:0,u:0,v:0})) for x in (groupQ,groupV)))
print("incident Q at k=1",[(i,j,S.expand(groupQ.subs({k:1,u:i,v:j})))
                             for i,j in ((0,0),(1,0),(0,1))])
for H in P:
    rel=[j for j in P if j!=H and (H&j).bit_count()>=2]
    assigned=[P[j] for l,pp in zip(L,LP) if sub(l,H) for j in pp if P[j]!=H]
    assert len(assigned)==len(set(assigned)) and set(assigned)==set(rel)
print("grouping verified at each of the 14 possible dominant planes")
```
