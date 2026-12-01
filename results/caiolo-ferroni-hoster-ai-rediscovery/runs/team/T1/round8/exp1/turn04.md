```python
from itertools import product
from math import comb, factorial
from fractions import Fraction
import sympy as sp

# Alternative description: M is the one-step truncation of
# U_{a-1,a} + U_{b-1,b} + B_m. Check all subset ranks, not only flats.
def nr(k, i, j):
    return 1+(i>0)+(j>0) if k else min(3,min(2,i)+min(2,j))

shapes = [(3,3),(3,5),(5,5)]
checked = 0
for a,b in shapes:
    for m in range(4,25):
        r = a+b+m-3
        for k,i,j in product(range(m+1),range(a+1),range(b+1)):
            assert k+i+j-3+nr(m-k,a-i,b-j) == min(r,k+min(i,a-1)+min(j,b-1))
            checked += 1
print("truncation identity checked on",checked,"subset types")

# An explicit gamma polynomial for the whole family. Use permutations of
# R=m+a+b-2 letters partitioned into consecutive blocks of sizes a-1,b-1,m.
# Require stable descents including R-1, and give weight u_A*u_B*t^(des-1),
# where u_A,u_B are the within-block ranks of the last A and B letters.
# Reason: before truncation, the last A cover adds the last two elements,
# so after standardization its multiplicity is a minus its last local rank;
# likewise for B. Truncation forces an ascent at position R-1 in the
# ambient flag h-vector. Complementing the labels gives the stated rule.
W = 1 << 192
assert 16*factorial(32) < W

def perm_gammas(a,b):
    lim = (a-1,b-1,24)
    states = {(0,0,0): {(-1,0,False): 1}}
    rows = {}
    for v in product(*(range(n+1) for n in lim)):
        st = states.pop(v,{})
        if v[:2] == lim[:2] and v[2] >= 4:
            R = sum(v)
            val = sum(val for (_,_,desc),val in st.items() if desc)
            val, tail = divmod(val,W)
            assert tail == 0
            g = []
            for _ in range((R-2)//2+1):
                val,c = divmod(val,W)
                g.append(c)
            assert val == 0 and min(g)>0
            rows[v[2],a,b] = g
        for h in range(3):
            if v[h] == lim[h]:
                continue
            nv = list(v)
            nv[h] += 1
            dst = states.setdefault(tuple(nv),{})
            for j in range(1,nv[h]+1):
                weight = j if h<2 and nv[h]==lim[h] else 1
                for (prev,last,wasdesc),val in st.items():
                    desc = prev>h or (prev==h and last>=j)
                    if desc and wasdesc:
                        continue
                    key = (h,j,desc)
                    dst[key] = dst.get(key,0) + val*weight*(W if desc else 1)
    return rows

rows = {}
for a,b in shapes:
    rows.update(perm_gammas(a,b))

# Independently verify the explicit permutation sum against the cyclic-flat
# complement recursion evaluated once at W (no coefficient carries).
J, rho = {}, {}
powers = [W**s for s in range(35)]
steps = [(W*p-1)//(W-1) for p in powers]
for v in product(range(25),range(6),range(6)):
    k,i,j = v
    rn = nr(*v)
    if any(nr(k-(s==0),i-(s==1),j-(s==2))<rn for s in range(3) if v[s]):
        continue
    r = rho[v] = sum(v)-rn
    agg = [0]*(r+1)
    for u in product(*(range(n+1) for n in v)):
        if u in J:
            agg[r-rho[u]] += comb(k,u[0])*comb(i,u[1])*comb(j,u[2])*J[u]
    J[v] = powers[r]-sum(x*y for x,y in zip(steps,agg))
    if v in rows:
        assert sum(c*powers[s]*(1+W)**(r-1-2*s) for s,c in enumerate(rows[v])) == (-1)**r*J[v]
assert len(rows)==63
print("weighted restricted-permutation formula equals exact H* in all",len(rows),"cases")

def gamma(H):
    n = len(H)-1
    h = H[:]
    g = []
    for j in range(n//2+1):
        g.append(h[j])
        for i in range(n-2*j+1):
            h[i+j] -= g[-1]*comb(n-2*j,i)
    assert not any(h)
    return g

def floor_mesh(q):
    e = q.numerator.bit_length()-q.denominator.bit_length()
    if Fraction(2)**e > q:
        e -= 1
    step = Fraction(2)**(e-1)
    return step*(q//step)

t = sp.symbols("t")
A = [1]
cuts = {}
for r in range(1,32):
    A = [(r-k)*(A[k-1] if k else 0)+(k+1)*(A[k] if k<len(A) else 0)
         for k in range(r)]
    if r<7:
        continue
    P = sp.Poly.from_list(gamma(A)[::-1],t,domain="ZZ")
    isol = P.intervals(eps=sp.Rational(1,2**75),fast=True)
    cuts[r] = []
    for (lo,hi),mult in list(reversed(isol))[1:]:
        q = floor_mesh(Fraction(-hi))
        assert mult==1 and q==floor_mesh(Fraction(-lo))
        cuts[r].append(q)

scores = []
for v,g in rows.items():
    k,a,b = v
    d = len(g)-1
    assert g[0]*2 == (a-1)*(b-1)*(2*k+a+b-2)
    assert len(cuts[rho[v]]) == d-1
    for j,q in enumerate(cuts[rho[v]],1):
        p,h = q.numerator,q.denominator
        s = (-1)**j*sum(c*(-p)**l*h**(d-l) for l,c in enumerate(g))
        assert s>0
        scores.append((s,v,j,q))
for name,vals in [("requested 18",[x for x in scores if x[1][0]%4==0]),("all 63",scores)]:
    s,v,j,q = min(vals)
    print(name, "strict cut inequalities",len(vals),"minimum cleared signed evaluation",
          s,"at (m,a,b)",v,"cut index",j,"q",q)
```
