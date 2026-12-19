```python
from itertools import combinations
from functools import lru_cache
from fractions import Fraction as Q
from collections import Counter
import sympy as S
from scipy.optimize import linprog

# Independent q=2 check: enumerate flats from the rank oracle, not the orbit counts.
n, E = 14, (1 << 14)-1
def bits(A):
    return [i for i in range(n) if A >> i & 1]
def mask(xs):
    return sum(1 << i for i in xs)
def core_rank(A):
    span = {0}
    for i in bits(A):
        span |= {v ^ (i+1) for v in span}
    return len(span).bit_length()-1
cr = [core_rank(A) for A in range(128)]
rank = [min(4, cr[A & 127] + (A >> 7).bit_count()) for A in range(E+1)]
flats = [A for A in range(E+1)
         if all(rank[A | (1 << i)] > rank[A] for i in bits(E ^ A))]
proper = [A for A in flats if A not in (0,E)]
marked = [A for A in flats if rank[A] == 2 and (A & 127).bit_count() == 1
          and (A >> 7).bit_count() == 1
          and ((bits(A)[0]+1) & (bits(A)[1]-6)).bit_count() % 2 == 0]
jcount = {H:sum(H & L == L for L in marked) for H in flats if rank[H] == 3}
print("rank histogram, marks, hyperplane j histogram:",
      sorted(Counter(rank[A] for A in flats).items()),len(marked),sorted(Counter(jcount.values()).items()))

# GL(3,2) acts on exteriors by its action on the corresponding core lines.
lines = [mask(i for i in range(7) if ((i+1) & u).bit_count()%2 == 0) for u in range(1,8)]
group = []
for i in range(1,8):
    for j in range(1,8):
        for k in range(1,8):
            f = [((i if p&1 else 0) ^ (j if p&2 else 0) ^ (k if p&4 else 0))-1 for p in range(1,8)]
            if -1 in f: continue
            g = f + [7+lines.index(mask(f[t] for t in bits(L))) for L in lines]
            group.append({A:mask(g[t] for t in bits(A)) for A in flats})
intervals = {(A,B) for A in flats for B in flats if A != B and A & B == A}
todo = intervals.copy()
reps = []
while todo:
    A,B = min(todo)
    orbit = {(g[A],g[B]) for g in group}
    reps.append((A,B,len(orbit)))
    todo.difference_update(orbit)
print("group size, strict intervals, interval orbits:",len(group),len(intervals),len(reps))

def check(a,c,b,t,z):
    heights = {A:0 for A in flats}
    heights.update({L:c for L in marked})
    heights.update({H:(0,b,t,z)[j] for H,j in jcount.items()})
    heights[E] = a
    # Interval LP witnesses: numerical oracle only proposes, rational arithmetic decides.
    denoms = Counter()
    for A,B,orb in reps:
        U = bits(B ^ A)
        gs = [G for G in flats if G not in (A,B) and G&A == A and G&B == G]
        rows = [[int(G >> i & 1) for i in U] for G in gs]
        rhs = [heights[G]-heights[A] for G in gs]
        d = heights[B]-heights[A]
        if rows:
            sol = linprog([0]*len(U),A_ub=[[-v for v in r] for r in rows],b_ub=[-s for s in rhs],
                          A_eq=[[1]*len(U)],b_eq=[d],bounds=(None,None),method='highs')
            assert sol.success,(A,B,sol.message)
            w = [Q(float(v)).limit_denominator(10000) for v in sol.x]
        else:
            w = [Q(d)]+[Q(0)]*(len(U)-1)
        assert sum(w)==d and all(sum(v*x for v,x in zip(w,r))>=s for r,s in zip(rows,rhs))
        for v in w: denoms[v.denominator]+=1
    # Compute D^3 solely by repeated use of (1.1) and complete flag degrees.
    @lru_cache(None)
    def degree(chain):
        if len(chain)==3: return 1
        w = [0]*n
        for A,B in zip((0,)+chain,chain+(E,)):
            w[bits(B^A)[0]] = heights[B]-heights[A]
        ans=0
        for G in proper:
            if G in chain or not all((G&H in (G,H)) for H in chain): continue
            coeff = sum(w[i] for i in bits(G))-heights[G]
            if coeff: ans += coeff*degree(tuple(sorted(chain+(G,),key=rank.__getitem__)))
        return ans
    # -chi(-D) via successive restrictions to each exceptional divisor.
    P = (a-1)*(a-2)*(a-3)//6
    for H in jcount:
        for i in range(1,heights[H]+1):
            P -= (1-i)*(2-i)//2
    for L in marked:
        above = [H for H in jcount if H&L==L]
        s = a-sum(heights[H] for H in above)
        for i in range(1,c+1):
            P -= (1-i)*(1-s+i*(1-len(above)))
    print("tuple (a,c,b,t,z)",(a,c,b,t,z),"all rational interval witnesses verified;",
          "denominators",sorted(denoms),"Chow volume",degree(()),"signed Euler",P)
for par in [(3,0,0,0,1),(10,1,1,2,3),(20,2,2,4,6)]:
    check(*par)

# Simplify the all-q bound: prove each coarse summand is decreasing on q>=3.
q,u = S.symbols("q u",positive=True)
m,k = q*q+q+1,q+1
terms = [3*m*q*q/k**5,4*k*q/m**2,m/(q*q*k),m*(2*q+1)/k**4]
for expr in terms:
    negder = S.factor(-S.diff(expr,q))
    num,den = S.fraction(negder)
    coeff = S.Poly(num.subs(q,u+3),u).all_coeffs()
    assert min(coeff)>0
    print("summand",expr,"at q=3:",expr.subs(q,3),"; -derivative numerator in q-3:",coeff,"den:",den)
print("uniform q>=3 bound:",(terms[0]+terms[1]).subs(q,3)+max(e.subs(q,3) for e in terms[2:]))
```
