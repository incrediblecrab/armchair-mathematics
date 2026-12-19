```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, combinations_with_replacement
from math import comb, factorial, prod

E, L, K = 255, 33, 66
def sub(P, B):
    return P & B == P

def primal(S):
    span = {0}
    for i in range(1, 8):
        if S & (1 << (i-1)):
            span |= {x ^ i for x in span}
    return min(3, len(span).bit_length()-1 + int(bool(S & 128)))

rk = [S.bit_count()-3+primal(E ^ S) for S in range(256)]
flats = [S for S in range(256) if all(rk[S | (1 << i)] > rk[S]
         for i in range(8) if not S & (1 << i))]
special = {15,29,108,158,204}
base = {G: 8 if G == E else 5 if G in special else
        3*sub(3,G)+2*sub(12,G) for G in flats}
above = {P: [G for G in flats if P != G != E and sub(P,G)] for P in flats}
lines = [G for G in flats if rk[G] == 2 and not any(
         sub(G,H) for H in (15,29,108,158))]
assert L in lines and K in lines

def C(n,k):
    return prod(n-i for i in range(k))//factorial(k)

# Independent geometric computation: realize the free point by (1,u,u^2)
# over F_2(u), then dualize. On the modified subspace for G inside P,
# the normal bundle consists of c=r(G)-r(P) copies of
# O(H - sum_{J strictly above G} E_J).
# For the j-th positive exceptional twist, O_E(-j) has Euler pushforward
# (-1)^(c-1) binom(j-1,c-1) times that normal line to the j-th power.
def blowup(z,scale,breakdown=False):
    assert all(z[P] <= z[G] for P in flats for G in above[P])
    @lru_cache(None)
    def chi(P,k):
        return sum(terms(P,k))
    def terms(P,k):
        n = 4-rk[P]
        ans = [C(n-scale*z[E]+k,n)] + [0]*4
        for G in above[P]:
            c = rk[G]-rk[P]
            for j in range(c,scale*z[G]-k+1):
                ans[c] += (-1)**(c-1)*comb(j-1,c-1)*chi(G,k+j)
        return ans
    return terms(0,0) if breakdown else chi(0,0)

@lru_cache(None)
def hall(w):
    unions = [(0,0)]
    for G in w:
        new = [(H | G,n+1) for H,n in unions]
        if any(rk[H]<=n for H,n in new):
            return False
        unions += new
    return True

def llpp(z):
    y = {}
    for G in flats:
        a = z[G]-sum(v for H,v in y.items() if sub(H,G))
        if a:
            y[G] = a
    V,Q = 0,0
    for k in range(5):
        for w in combinations_with_replacement(y,k):
            if hall(w):
                m = Counter(w)
                Q += (-1)**k*prod(C(y[G],v) for G,v in m.items())
                if k == 4:
                    V += (24//prod(factorial(v) for v in m.values())
                          * prod(y[G]**v for G,v in m.items()))
    return V,Q

@lru_cache(None)
def evaluate(pencils):
    z = {G: base[G]+sum(sub(X,G) for X in pencils) for G in flats}
    V,Q = llpp(z)
    values = [blowup(z,k) for k in range(5)]
    # Fourth finite difference of chi(-kD) is precisely deg(D^4).
    assert Q == values[1] and V == sum((-1)**k*comb(4,k)*values[k]
                                         for k in range(5)), (pencils,V,Q,values)
    if pencils in ((),(L,),(K,),tuple(sorted((L,K)))):
        print("primary node",pencils,"chi(-kD), k=0..4:",values,
              "chi(-D) terms [P^4,c=1,2,3,4]:",blowup(z,1,True),flush=True)
    return V,Q

v0,q0 = evaluate(())
print("eligible line masks:",lines,flush=True)
single = {X:evaluate((X,)) for X in lines}
print("single-pencil increments (V,Q):",
      {X:(v-v0,q-q0) for X,(v,q) in single.items()},flush=True)
mixed = Counter()
survivors = []
for X,Y in combinations(lines,2):
    v1,q1 = single[X]
    v2,q2 = single[Y]
    v3,q3 = evaluate((X,Y))
    vm,qm = v3-v1-v2+v0,q3-q1-q2+q0
    mixed[vm,qm] += 1
    for A,B in ((X,Y),(Y,X)):
        for s in (0,1,2):
            lo,hi = max(0,2-s),None  # necessary cut 15 <= 12+2(s+t)
            # Each pair (intercept,slope) imposes intercept+slope*t >= 0.
            ineq = [(v0+s*(single[A][0]-v0)-1,single[B][0]-v0+s*vm),
                    (-1-q0-s*(single[A][1]-q0),-(single[B][1]-q0+s*qm))]
            for h,m in ineq:
                if m > 0:
                    lo = max(lo,-(h//m))
                elif m < 0:
                    hi = h//(-m) if hi is None else min(hi,h//(-m))
                elif h < 0:
                    hi = -1
            if hi is None or lo <= hi:
                survivors.append((A,B,s,lo,hi))
print("pair counts by mixed increment (V,Q):",dict(sorted(mixed.items())))
print("ordered slices surviving failed-cut and numerical inequalities:",
      len(survivors),survivors[:100])
```
