```python
from functools import cache
from itertools import groupby
from math import comb, factorial

# Check the central polynomial against three specializations of the defining
# symmetrizer, without using Schur coefficients, Kostka numbers or bit hops.
c = tuple(map(int, """
32834193098697741359313 898818787647498505207797 11973526835648752028672712
103433114953166640610607610 651433699192866836526916349 3188622232969835010555647281
12626808242714403125699678312 41578408340407373796621419661 116133047054859779955155072370
279288859513212467139882102996 585049273790424317559124716095 1077333331647202427084445659364
1756779123470035034808659215464 2551971933703985083684112018460 3318359976742499997688080226446
3877557029127789947418560243734 4084499745356638174698905220102 3887984644508183384075856524654
3350400200140312981603783058530 2616766941281446864332996327630 1853336982953443496403632839892
1190051816353496325724506509423 691988954498631382853059360067 363502467145805422162374566538
171760893556787184579855366262 72464234342831650317735251743 26936465518860404682090070290
8595945859908928361768448301 2216271234880582416574144709 374788676306364574513742376
-18757452859977172637621779 -49518482066716787378046987 -25825315017671706927276361
-9416973730882108852586199 -2691367850172164404603092 -589356104397742177819406
-76132613375760132624598 10465111363084882994990 11972436923385345962697
5473490793466101448284 1928304872155114798336 586940946349327531642
161100718817070657821 40728507602243845624 9603551477683464323
2130008781399000941 447245502852988983 89370866816288879 17066956194880165
3124244673876251 549138471244165 92694558763826 15010774579895 2327636756434
344877203194 48733689537 6558920348 840203417 102433926 11888491
1314094 138423 13904 1330 121 11 1
""".split()))
assert len(c) == 67

# At t=0, A(x^(3rho))/Delta = prod(x_i^2+x_i*x_j+x_j^2).
# At t=1, A(x^(2rho))/Delta times prod(x_i+x_j) = prod(x_i+x_j)^2.
# Compute both product coefficients in one recursion over residual contents.
@cache
def pair_products(a):
    n = len(a)
    if n <= 1:
        return (1, 1) if not any(a) else (0, 0)
    if a[0] < 0 or a[-1] > 2*(n-1) or sum(a) != n*(n-1):
        return 0, 0
    groups = [(v, len(tuple(g))) for v, g in groupby(a[1:])]
    p = q = 0

    def choose(i, left, rest, weight, mixed):
        nonlocal p, q
        if i == len(groups):
            if left == 0:
                u, v = pair_products(tuple(sorted(rest)))
                p += weight*u
                q += (weight*v) << mixed
            return
        v, m = groups[i]
        # Of the m edges, j edges give 1 to the removed vertex, h give 2.
        for h in range(min(m, left//2)+1):
            for j in range(min(m-h, left-2*h)+1):
                g = m-h-j
                if (g and v < 2) or (j and v < 1):
                    continue
                choose(i+1, left-2*h-j, rest+(v-2,)*g+(v-1,)*j+(v,)*h,
                       weight*comb(m,h)*comb(m-h,j), mixed+j)
    choose(0, a[0], (), 1, 0)
    return p, q

p0, p1 = pair_products((11,)*12)
print("central product checks: (computed, independently expected)",
      "t=0", (c[0],p0), "t=1", (sum(c),p1), flush=True)

# At t=u-1 each pair factor in the original symmetrizer is
# 1+u*x_j/(x_i-x_j). Every vertex must meet a selected edge because all
# lambda_i are even but all alpha_i are 11. At u^6 only the unique matching
# of complementary lambda entries works. Each matched pair must place its
# larger lambda earlier in the geometric expansion chamber.
jet = [sum((-1)**(k-r)*comb(k,r)*c[k] for k in range(r,67)) for r in range(7)]
print("central Taylor coefficients [u^0..u^6] at t=-1+u:", jet, flush=True)
assert (c[0], sum(c)) == (p0, p1)
assert jet == [0]*6+[factorial(12)//2**6]

# Aggregate the complete independent run (26 conjugacy representatives).
# Columns are mass, orbit size under alpha -> 22-reverse(alpha),
# number of negative degrees, number of zero degrees.
records = [
 (0,1,7,0),(1,1,7,1),
 (2,1,7,3),(2,2,7,2),(2,1,7,2),
 (3,1,6,5),(3,2,7,4),(3,2,7,3),(3,1,7,3),(3,2,7,3),(3,1,7,3),
 (4,1,6,7),(4,2,6,6),(4,2,6,6),(4,2,6,5),(4,2,6,4),
 (4,1,6,5),(4,2,6,5),(4,2,7,4),(4,2,7,4),(4,1,7,4),
 (4,2,7,4),(4,2,7,4),(4,1,7,4),(4,2,7,4),(4,1,7,4)]
total = [0]*4
for m in range(5):
    rows = [(s,n,z) for mass,s,n,z in records if m==mass]
    stats = (sum(s for s,n,z in rows), sum(s*n for s,n,z in rows),
             sum(s*z for s,n,z in rows), sum(s*(67-n-z) for s,n,z in rows))
    print("mass", m, "(contents, negative, zero, positive)", stats)
    total = [x+y for x,y in zip(total,stats)]
print("total", total)
```
