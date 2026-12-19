```python
from itertools import combinations
import sympy as S

E = 127
def mask(s): return sum(1 << (int(i)-1) for i in s)
T = list(map(mask, ("123","145","167","246","257","347","356")))
U = [E^t for t in T]
P = T+U
pts = [1<<i for i in range(7)]
L = [i|j for i,j in combinations(pts,2)]
def sub(x,y): return x&y==x
def C2(x): return x*(x-1)/2
def C3(x): return x*(x-1)*(x-2)/6
def zero(x): assert S.expand(x)==0

# Unbounded test around a heavy plane H of weight a-k. Nonincident
# planes (meeting H in at most a point) have weight <= k by [0,E]
# or [p,E]. The same holds for pairs outside H. Group each internal
# pair with the two other planes through it, of weights c+u,c+v:
# u,v >= 0 and u+v <= k by [0,J] and [L,E].
for H in P:
    assigned = [J for l in L if sub(l,H) for J in P if J!=H and sub(l,J)]
    noninc = [J for J in P if J!=H and (H&J).bit_count()<=1]
    assert len(set(assigned))==len(assigned)
    assert set(assigned+noninc)==set(P)-{H}
    for l in L:
        blocks=[J^l for J in P if sub(l,J)]
        assert len(blocks)==3 and sum(i.bit_count() for i in blocks)==(E^l).bit_count()
        assert (blocks[0]|blocks[1]|blocks[2])==E^l
    if H in T:
        assert set(noninc)==(set(T)-{H})|{E^H}
        for p in pts:
            if not p&H: continue
            t1,t2=[t for t in T if t!=H and t&p]
            assert ((H^p)|(t1^p)|(t2^p))==E^p
            assert not ((H^p)&(t1^p) or (H^p)&(t2^p) or (t1^p)&(t2^p))
        for t in T:
            if t==H: continue
            # Of the six complement incidences on the three pairs of t,
            # five belong to planes incident with an internal pair of H.
            six=[J for l in L if sub(l,t) for J in U if sub(l,J)]
            assert len(six)==6 and sum(J in assigned for J in six)==5
    else:
        assert noninc==[E^H]
        for p in pts:
            if not p&H: continue
            # At p, the colors on the three mixed pairs are precisely the
            # colors on the three internal pairs. Their sum is <= k by [p,E].
            def colors(qs):
                return sorted(next(t for t in T if sub(p|q,t)) for q in qs)
            assert colors(q for q in pts if q&H and q!=p)==colors(q for q in pts if not q&H)

a,k,c,u,v,s=S.symbols("a k c u v s")
base=C3(a-1)-C3(a-k)
group_loss=C3(c+u)+C3(c+v)+C2(c)*(k-2*c-u-v+3)+4*C3(c)
zero(group_loss-((k-1)*C2(c)+c*(C2(u)+C2(v))+C3(u)+C3(v)))
# Each pair of color c has a triple of weight >= 2c and two
# complements of weight >= c. So its ungrouped line loss is <= a*C2(c).
zero(a*C2(c)-(C2(c)*(a+3-4*c)+4*C3(c))-(8*c-1)*C2(c)/3)
# For H a triple of color s, sum the line losses over all three
# pairs of another color c. The five incident complements weigh >= s.
zero((3*a-5*s)*C2(c)-(C2(c)*(3*a+9-7*c-5*s)+12*C3(c))-(3*c-1)*C2(c))

# k=0 gives V=0, and k=1 gives Q=0 (all outside pair and nonincident
# plane losses vanish). For k>=2 use C_j(u)+C_j(v)<=C_j(k), j=2,3.
# For H a triple: the six other triple weights form three pairs with
# sum <= k. Their colors in each pair sum to <= floor(k/2).
# The seventh nonincident plane is its complement. Also 2s <= a-k.
halfbound=k*(k-2)/8  # >= C2(floor(k/2)) for integer k>=2.
triple_lb=(base-3*(k-1)*C2(s)-3*s*C2(k)-7*C3(k)
           -(3*a-5*s)*3*halfbound)
zero(S.diff(triple_lb,s,2)+3*(k-1))
# Concavity: the minimum lower bound is attained at one of the endpoints.
lbsT=[triple_lb.subs(s,0),triple_lb.subs(s,(a-k)/2)]

# For H a complement: its six edge colors have total <= 2k and
# sum C2(c) <= 2*C2(k), summing the four vertex bounds above.
# Outside H these colors occur twice each; the remaining color occurs
# three times and is <= floor(k/2) since its triple is disjoint from H.
lbsU=[base-(4*k-2)*C2(k)-7*C3(k)-a*(4*C2(k)+3*halfbound)]

x,y=S.symbols("x y")
def certificate(polys,M,A):
    # k=2+x and a=A+Mx+y; nonnegative integer coefficients of 48*LB
    # suffice throughout this unbounded sector.
    return [S.Poly(48*f.subs({k:2+x,a:A+M*x+y}),x,y) for f in polys]
def good(pp): return all(all(t>=0 for t in f.coeffs()) for f in pp)
for name,polys,M in (("triple",lbsT,8),("complement",lbsU,7)):
    A=next(i for i in range(4,50) if good(certificate(polys,M,i)))
    pp=certificate(polys,M,A)
    assert all(f.domain==S.ZZ for f in pp)
    print(name,"Q>=0 for every k>=2, a >=",M,"*(k-2) +",A)
    for f in pp: print("  coefficient certificate:",f.as_expr())
    cutoffs=[]
    for K in range(2,11):
        fk=[f.subs(k,K) for f in polys]
        cutoff=next(i for i in range(K,M*(K-2)+A+1)
                    if good([S.Poly(48*f.subs(a,i+y),y) for f in fk]))
        cutoffs.append(cutoff)
    print("  sufficient a thresholds for k=2,...,10:",cutoffs)
```
