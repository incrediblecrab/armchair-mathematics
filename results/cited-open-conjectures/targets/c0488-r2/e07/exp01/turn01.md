```python
from itertools import product, combinations
from math import comb

def divs(v):
    return {v[:i] + (x-1,) + v[i+1:] for i,x in enumerate(v) if x}

def layers(n):
    box = list(product(range(3), repeat=n))
    return {t: [v for v in box if sum(v) == t] for t in range(-3, 2*n+3)}

def growth(P, Q, exhaustive):
    ans = []
    for a in range(len(P)+1):
        choices = combinations(P, a) if exhaustive else [P[:a]]
        ans.append(max(sum(divs(v) <= set(C) for v in Q) for C in choices))
    return ans

B, F = layers(3), layers(4)
g = {t: growth(B[t], B[t+1], True) for t in range(-2, 8)}
for t in range(6):
    for a,b in product(range(len(B[t])+1), range(len(B[t+1])+1)):
        assert (b <= g[t][a]) == (len(B[t])-a <= g[5-t][len(B[t+1])-b])
print("ternary quotient growth caps, degrees 0 through 5:", [g[t] for t in range(6)])

P = [v for v in product(range(3), repeat=3) if sum(v)==2]
def shadow(C):
    return {v[:i]+(v[i]+1,)+v[i+1:] for v in C for i in range(3)}
b3 = [0]
for k in range(1,7):
    bounds = []
    for C in combinations(P,k):
        D = shadow(C)
        for h in range(1,min(3,k)+1):
            p = sum(not any(v[h:]) for v in C)
            if p >= h:
                c = sum(not any(v[h:]) for v in D)
                bounds.append(len(D)-c+max(c,h*h,10 if h==3 and p>3 else 0)-h)
    b3.append(min(bounds))
print("restriction lower bounds:", b3)
print("bounded quadratic upper-shadow minima:", [7-g[2][6-k] for k in range(7)])
assert b3 == [7-g[2][6-k] for k in range(7)]

# At target degree t choose each factor to maximize its trace in degree t-i.
# Thus the next trace b_i in degree t+1-i is bounded by the previous a_{i-1}.
for t in range(8):
    caps = [-1]*(len(F[t])+1)
    for a in product(*(range(len(B[t-i])+1) for i in range(3))):
        b = [g[t][a[0]]] + [min(g[t-i][a[i]],a[i-1]) for i in (1,2)]
        caps[sum(a)] = max(caps[sum(a)], sum(b))
    assert caps == growth(F[t],F[t+1],False)
print("greedy three-layer growth matches four-variable lex growth in all 8 adjacent pairs")

# Independently optimize over actual downsets, not just Hilbert-function inequalities.
V = list(product(range(3),repeat=3))
masks = [0]
for j,v in enumerate(V):
    required = sum(1 << V.index(w) for w in divs(v))
    masks += [s | (1<<j) for s in masks if s & required == required]
low = [sum(1<<j for j,v in enumerate(V) if sum(v)<=3-i) for i in range(3)]
best = [82]*82
for mid in masks:
    bottom, top = {}, {}
    for s in masks:
        n = s.bit_count()
        if mid & s == mid:
            bottom[n] = min(bottom.get(n,82),(s & low[0]).bit_count())
        if mid & s == s:
            top[n] = min(top.get(n,82),(s & low[2]).bit_count())
    for i,x in bottom.items():
        for j,y in top.items():
            n = i+mid.bit_count()+j
            best[n] = min(best[n],x+(mid & low[1]).bit_count()+y)
box = list(product(range(3),repeat=4))
assert best == [sum(sum(v)<=3 for v in box[:n]) for n in range(82)]
print("ternary slice downsets:",len(masks))
for n in (14,16,37,38,39,40):
    print("length, minimum cumulative cubic rank, lex witness h:",
          n,best[n],[sum(sum(v)==t for v in box[:n]) for t in range(9)])

def mac2(a):
    j = max(j for j in range(1,10) if comb(j,2)<=a)
    r = a-comb(j,2)
    return comb(j+1,3)+comb(r+1,2)

omega = sorted((v for v in product(range(4),repeat=5)
                if sum(v)==3 and 3 not in v[1:4]),reverse=True)
ci = [sum(sum(v)==t for v in product(range(2),range(3),range(3),range(3)))
      for t in range(8)]
print("(2,3,3,3) CI h:",ci)
for r in (10,11):
    v = omega[r-4]
    pred = sum(x*3**(3-i) for i,x in enumerate(v[:4]))
    n, rank = pred+1, 35-r
    L, budget = sum(ci)-n, sum(ci[:4])-n+rank
    maxh = max(c for a in range(5) for b in range(comb(a+1,2)+1)
               for c in range(mac2(b)+1) if 1+a+b+c<=budget)
    print("r, tuple, prediction, excess length, cubic budget:",r,v,pred,n,rank)
    print("no-quadric h3 budget; linked length, H3 budget, Macaulay h3 cap, box H3 floor:",
          rank-15,L,budget,maxh,best[L])
```
