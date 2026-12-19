```python
from math import comb
from itertools import accumulate
from fractions import Fraction

P, A = 128, 128
M = P + 4*A + 2
tails = [tuple(accumulate(comb(m, k) for k in range(m + 1))) for m in range(M + 1)]

def L(m, r):
    return 0 if r < 0 else tails[m][min(m, r)]

def katona(m, p):
    odd = (m - p) % 2
    return L(m - odd, (m - p) // 2) << odd

def exceptional(i, j, d):
    return (i == 2 and j >= 1) or (j == d and i >= 1)

def h(i, j, d):
    return 2 if exceptional(i, j, d) else 0 if exceptional(2-i, d-j, d) else 1

def trace_sum(p, a, d):
    x, b = p + 2*a, a + 1
    return sum(comb(2, i)*comb(d, j)*L(x, a+t-1)*L(x-d, b+t-1-i-j)
               for i in range(3) for j in range(d+1) for t in [h(i, j, d)])

# Direct check from the definitions, including pairs with equal members.
p, a, d = 2, 1, 2
x, y, b = p+2*a, p+2*a+2, a+1
family = []
for f in range(1 << (x+y)):
    v = f >> x
    t = h((v & 3).bit_count(), ((v >> 2) & ((1 << d)-1)).bit_count(), d)
    if x-(f & ((1 << x)-1)).bit_count() <= a+t-1 and v.bit_count() <= b+t-1:
        family.append(f)
mi = min((f & g).bit_count() for f in family for g in family)
mo = x+y-max((f | g).bit_count() for f in family for g in family)
assert len(family) == trace_sum(p, a, d) and min(mi, mo) >= p
print("direct (n,p,a,d,size,min intersection,min common omissions):",
      (x+y,p,a,d,len(family),mi,mo))

splits = optimal = tested = ties = wins = 0
best_abs = best_rel = None
best_d_is_b = 0
examples = {(2,1), (2,3), (2,8), (2,16), (4,8), (16,8)}
for p in range(2, P+1):
    K = [0]*p + [katona(m,p) for m in range(p,p+4*A+3)]
    for a in range(1, A+1):
        x, b = p+2*a, a+1
        n = 2*x+2
        B = max(K[k]*K[n-k] for k in range(p,n-p+1))
        T = K[x+2]*K[x]  # h=i: the unperturbed two-coordinate transfer
        splits += 1
        if T != B:
            continue
        optimal += 1
        u,v,w = (L(x,r) for r in (a-1,a,a+1))
        top = None
        for d in range(2,b+1):
            m = x-d
            # Only (i,j)=(0,d),(1,d),(1,0),(2,0) differ from h=i.
            delta = ((v+2*w)*L(m,b-d) - (u+2*v)*L(m,b-1-d)
                     - (w+2*v)*L(m,b-1) + (v+2*u)*L(m,b-2))
            F = T+delta
            if (p <= 10 and a <= 12) or (p,a) in examples:
                assert F == trace_sum(p,a,d)
            tested += 1
            ties += delta == 0
            wins += delta > 0
            rec = (n,p,a,d,F,B)
            if best_abs is None or delta > best_abs[0]:
                best_abs = (delta,rec)
            if best_rel is None or delta*best_rel[1] > best_rel[0]*B:
                best_rel = (delta,B,rec)
            if top is None or delta >= top[0]:
                top = (delta,d)
            if delta > 0 and wins <= 3:
                assert F == trace_sum(p,a,d)
                print("POSITIVE (n,p,a,d,F,B):", rec)
        best_d_is_b += top[1] == b
        if (p,a) in examples:
            print("example (p,a,b,best d,F,B,delta):",
                  (p,a,b,top[1],B+top[0],B,top[0]))
print("splits, optimal splits, perturbations, ties, positives, splits with d=b best:",
      splits,optimal,tested,ties,wins,best_d_is_b)
print("largest integer difference, (n,p,a,d,F,B):",best_abs)
print("largest relative difference, (n,p,a,d,F,B):",Fraction(*best_rel[:2]),best_rel[2])
```
