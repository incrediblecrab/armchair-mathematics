```python
from itertools import combinations
from collections import Counter
from math import comb

def mask(s):
    return sum(1 << i for i in s)

B = [mask((i,i+4)) for i in range(4)]
X = B[0] | B[2]
Q = [i|j for i,j in combinations(B,2) if i|j != X]
H = Q + [mask(s) for s in combinations(range(8),3)
         if not any(mask(s)&q == mask(s) for q in Q)]
L = [mask(s) for s in combinations(range(8),2)]
K = sorted([sum(h&l == l for h in H)-1 for l in L], reverse=True)
assert len(H)==41 and sum(K)==110

# Charge the line volume credit to its incident hyperplanes.
# If b_l=1, the [l,E] bound gives line credit <= k_l-1.
# For the active-line graph inside H, [p,H] gives
# deg_H(p) <= c_H for every p in H. In particular at height one
# the graph is a matching. Thus for a low H, its incident credit
# (number of active edges) minus c_H^3 is <= 0 on a triple and
# <= 1 on a quad; at height >=2 the cube already pays for all edges.
# For a tall H use the full edge count, keeping its cube separately.
# If there are n tall planes and s active lines, the net credit is
# bounded BOTH by the s largest k_l-1 and by this recharged total.
def credit(n,s):
    q = min(n,len(Q))
    tall_edges = q*min(s,6)+(n-q)*min(s,3)
    # Maximizing over the actual number of tall quads avoids assuming
    # that q=min(n,5) also maximizes the low-quad contribution at small s.
    charged = max(j*min(s,6)+(n-j)*min(s,3)
                  +(len(Q)-j)*int(s>=2)-s
                  for j in range(max(0,n-36),q+1))
    return min(sum(K[:s]),charged)

credits = [max(credit(n,s) for s in range(len(L)+1)) for n in range(len(H)+1)]
print("Net credit bounds for n=2..16:",credits[2:17])

def patterns(a):
    target = comb(a-1,3)+1
    budget = a**3+sum(K)-1
    lim = {t:min(len(H),a*a*min(max(K)+1,(a-1)//(t-1))//(t*t))
           for t in range(3,a)}
    ret = []
    for m in range(3,a):
        hi = min(lim[m],budget//m**3)
        if 2*m>a:
            hi = min(hi,4 if 2*m==a+1 else 1)
        for n in range(1,hi+1):
            def visit(t,left,need,used,pat):
                if t<3:
                    if need<=0 and used>=2:
                        ret.append((pat,budget-left-a**3,used))
                    return
                if used>lim[t] or need>min((len(H)-used)*comb(t,3),left*comb(t,3)//t**3):
                    return
                for k in range(min(lim[t]-used,left//t**3)+1):
                    visit(t-1,left-k*t**3,need-k*comb(t,3),used+k,
                          pat+(((t,k),) if k else ()))
            visit(min(m-1,a+1-m),budget-n*m**3,target-n*comb(m,3),n,((m,n),))
    return ret

all_rows=[]
for a in range(4,68):
    for pat,gap,n in patterns(a):
        all_rows.append((credits[n]-gap,a,pat,gap,n,credits[n]))
print("Old cube-budget multisets:",len(all_rows))
print("Counts by a:",dict(sorted(Counter(a for _,a,*_ in all_rows).items())))
print("Largest new integer V upper bounds (Vub, a, heights, cube gap, n, credit):")
for row in sorted(all_rows,reverse=True)[:12]:
    print(row)
survivors=[r for r in all_rows if r[0]>0]
print("Positive-volume possibilities after recharging:",len(survivors))
for r in survivors:
    print("remaining",r)
```
