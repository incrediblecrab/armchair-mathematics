```python
from fractions import Fraction
from functools import lru_cache
from math import comb, lcm

# Size 25: bound the SAME bonus objective by splitting at a coordinate
# whose less frequent value occurs as few times as possible. Let C be
# that slice, A the larger one. Every variable coordinate of C is also
# variable in A: otherwise a nonempty value class is smaller than |C|.
# Thus all r(C) such pair probes with the splitting coordinate shatter.
#
# For every other core probe S shattered by either slice, all missing
# modes on S are impossible. If both slices shatter S, all missing modes
# on S+j are impossible too. Relax every shattered four-probe's bonus
# to 42, without requiring its 42-mode to be compatible with B.

q = 25
w = (252,224,189,144,42,0)
target = 252*q

@lru_cache(None)
def down(n,r):
    v = 0
    for i in range(r,0,-1):
        if not n:
            break
        a = i
        while comb(a+1,i)<=n:
            a += 1
        n -= comb(a,i)
        v += comb(a,i-1)
    return v

def ballot(r):
    return [Fraction(comb(r,i)-(comb(r,i-1) if i else 0),comb(r,i))
            if i<=r//2 else Fraction(0) for i in range(5)]

# Verify the small odd bases directly. Dimension seven uses the reported
# seven-point inequality. An even dimension 2s inherits nonnegativity:
# append a final point to a ballot ordering on 2s-1. Every old ballot
# set and its one-point extension are ballot. The union/intersection of
# the two slices' shattered sets pays for both slices, with no top loss.
def check_odd(r):
    lm = [sum(1<<b for b in range(1<<r) if a&b not in (a,b))
          for a in range(1<<r)]
    n = 0
    bw = ballot(r)
    def visit(P,B):
        nonlocal n
        n += 1
        hh = [0]*5
        for s in range(1<<r):
            i = s.bit_count()
            if i<len(hh) and len({a&s for a in B})==1<<i:
                hh[i] += 1
        assert sum(x*y for x,y in zip(bw,hh))>=len(B)
        while P:
            b = P&-P
            P ^= b
            a = b.bit_length()-1
            visit(P&lm[a],B+(a,))
    visit((1<<(1<<r))-1,())
    return n

print("odd-base antichains checked:",[(r,check_odd(r)) for r in (1,3,5)],flush=True)

# If at most eight coordinates vary, the eight-point ballot inequality
# suffices even after discounting every shattered four-probe by 42.
# Charge its only negative coefficient against its four triple subsets.
deltas = [Fraction(w[i])-252*ballot(8)[i] for i in range(5)]
assert min(deltas[:4])>=0 and deltas[3]+Fraction(5,4)*deltas[4]>=0
print("<=8 active coordinates: coefficient differences",list(map(str,deltas)),
      "h4<=5*h3/4; excluded at every size",flush=True)

@lru_cache(None)
def vectors(n):
    ans = []
    for r in range(9):
        if comb(r,r//2)<n or (n==1 and r!=0) or (n!=1 and r==0):
            continue
        wt = ballot(r)
        d = lcm(*(x.denominator for x in wt))
        wi = [int(x*d) for x in wt]
        found = []
        # Pareto minima suffice: every term in the split cost is
        # nondecreasing in every shattered count, at fixed support.
        for h2 in range((comb(r,2) if n>=4 else 0)+1):
            if down(h2,2)>r:
                continue
            for h3 in range((comb(r,3) if n>=8 else 0)+1):
                if down(h3,3)>h2:
                    break
                for h4 in range((comb(r,4) if n>=16 else 0)+1):
                    if down(h4,4)>h3:
                        break
                    v = (1,r,h2,h3,h4)
                    if sum(v)<n or sum(x*y for x,y in zip(v,wi))<n*d:
                        continue
                    if not any(z[2]<=h2 and z[3]<=h3 and z[4]<=h4 for z in found):
                        found.append(v)
                    break
        ans.extend(found)
    return tuple(ans)

def cost(A,C):
    # For rank i>=2, if x probes shatter in both slices, the charge
    # is w_i*(a+c-x)+w_{i+1}*x, minimized at x=min(a,c).
    return (252+224*9+189*C[1]+sum(w[i]*max(A[i],C[i])+
            w[i+1]*min(A[i],C[i]) for i in range(2,5)))

for k in range(1,q//2+1):
    pairs = [(cost(a,c),a[1:],c[1:]) for a in vectors(q-k) for c in vectors(k)
             if c[1]<=a[1]]
    v,a,c = min(pairs)
    pending = [(aa,cc) for value,aa,cc in pairs if value<target]
    print("minimum column minority",k,"least forced cost",v,
          "score UB",31752+target-v,"unresolved Pareto pairs",len(pending),
          "minimizing [h1,h2,h3,h4] large/small",a,c,
          "open support pairs",sorted({(aa[0],cc[0]) for aa,cc in pending}),flush=True)
```
