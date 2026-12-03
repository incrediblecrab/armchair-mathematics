```python
from itertools import combinations
from collections import Counter
from math import comb
import sympy as sp

def mask(s):
    return sum(1 << i for i in s)

B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = sorted(Q+[mask(s) for s in combinations(range(8),3)
              if not any(mask(s)&q == mask(s) for q in Q)])
L = [mask(s) for s in combinations(range(8),2)]
ks = [sum(h&l == l for h in H) for l in L]

# For b=1 the line contribution to V is 3(s-a)-2(k-1) <= k-1.
# For b=0 it is zero. Thus V>=1 bounds the *integer* tall cube cost.
credit = sum(k-1 for k in ks)
print("line multiplicities",dict(Counter(ks)),"maximum total volume credit",credit)
assert credit == 110

# If 2m>a, maximum carriers meet pairwise in a line. No three
# can share a line since their excess demands sum to 3(m-1)>a-1.
cl = Counter()
def cliques(A,tail):
    cl[len(A)] += 1
    for i,h in enumerate(tail):
        if all((h&k).bit_count()==2 for k in A) and all(
            (h&k&j).bit_count()<2 for k,j in combinations(A,2)):
            cliques(A+(h,),tail[i+1:])
cliques((),H)
print("maximum-carrier cliques, labelled",dict(sorted(cl.items())))
assert max(cl)==4

# Certify a finite cutoff. f(c)=6*C(c,3), and g(c)=c^3/f(c)
# decreases for c>=3. P<0 means sum f(c) >= f(a-1)+6.
f = lambda z:z*(z-1)*(z-2)
g = lambda z:z*z/((z-1)*(z-2))
a,u,j = sp.symbols("a u j")
# (1) m<=a/2: every tall height has cube/score >=g(a/2).
assert sp.factor(f(a-1)*g(a/2)-a**3) == 3*a**2/(a-4)
# (2) 2m=a+1: at most four maxima; other ratios >= g(m-1).
m=(a+1)/2
assert sp.factor(4*m**3+(f(a-1)-4*f(m))*g(m-1)-a**3) == 3*a
# (3) 2m>=a+2: the unique maximum is m; others <=u=a+1-m.
# Put m=u+1+j, a=2u+j. A second tall carrier requires u>=3.
m=u+1+j
aa=2*u+j
gap=sp.factor(m**3+(f(aa-1)-f(m))*g(u)-aa**3-3*aa/2-1)
num=sp.Poly(sp.cancel(gap*2*(u-1)).subs(u,u+3).expand(),u,j)
assert all(c>=0 for c in num.coeffs())
print("case 3 excess above a^3+3a/2+1:",gap)
# For a>=68 all three lower bounds before the +6 score are
# >=a^3+3a/2+1. The additional six cost strictly more than six cubes.
assert 3*68//2+1+6 == credit-1
print("a >= 68 excluded for every nonsaturated maximum, independently of X")

# Enumerate ALL remaining tall multisets using the cube budget, without
# restricting the lower heights, their positions, or the support inside X.
# Another necessary bound: through a line there are at most
# floor((a-1)/(t-1)) demands >=t. Summing witness inequalities first
# on [p,E] then [empty,E] bounds the global number by a^2*k/t^2.
def patterns(a):
    budget=a**3+credit-1
    target=comb(a-1,3)+1
    rowlim={t:min(len(H),a*a*min(max(ks),(a-1)//(t-1))//(t*t))
            for t in range(3,a)}
    ret=[]
    for m in range(3,a):
        limit=min(rowlim[m],budget//m**3)
        if 2*m>a:
            limit=min(limit,4 if 2*m==a+1 else 1)
        for n in range(1,limit+1):
            def extend(t,left,need,used,pat):
                if t<3:
                    if need<=0 and used>=2:
                        ret.append(pat)
                    return
                if used>rowlim[t]:
                    return
                if need>min((len(H)-used)*comb(t,3),left*comb(t,3)//t**3):
                    return
                hi=min(rowlim[t]-used,left//t**3)
                for k in range(hi+1):
                    extend(t-1,left-k*t**3,need-k*comb(t,3),used+k,
                           pat+(((t,k),) if k else ()))
            extend(min(m-1,a+1-m),budget-n*m**3,target-n*comb(m,3),n,((m,n),))
    return ret

remaining={}
for a in range(4,68):
    rows=patterns(a)
    if rows:
        remaining[a]=rows
        print("a",a,"multisets",len(rows),"by maximum",
              dict(sorted(Counter(r[0][0] for r in rows).items())),
              "first",rows[0],flush=True)

# Intersect with the previous complete incidence exclusions. At 13
# only three maxima of 7 survived; at 14 only one maximum of 8.
for a,m,n in [(13,7,3),(14,8,1)]:
    rows=[r for r in remaining.get(a,[]) if r[0]==(m,n)]
    print("a",a,"after known maximum-support restriction",len(rows),
          "first five",rows[:5])
print("a>=15 still requiring incidence work:",[a for a in remaining if a>=15])
```
