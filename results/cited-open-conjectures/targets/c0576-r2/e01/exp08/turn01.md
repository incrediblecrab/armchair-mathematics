```python
from collections import Counter, defaultdict
from itertools import product

# D = a*alpha - sum_L w_L*x_L - sum_H h_H*x_H.
def C2(x):
    return x*(x-1)//2

def C3(x):
    return x*(x-1)*(x-2)//6

N = range(3, 13)
cap = 8
stats = defaultdict(Counter)
examples = defaultdict(list)

for u,v,s,t in product(range(cap+1), repeat=4):
    for n in N:
        # Necessary tests from the intervals [point,plane].
        b0 = max(u,v) + n*s
        c0 = max(v+t, n*t)
        e0 = max(2*s, s+t)
        if max(b0,c0,e0) > cap:
            continue
        for b,c,e in product(range(b0,cap+1), range(c0,cap+1), range(e0,cap+1)):
            rows = ((2,u,3,3*b), (2,v,n+2,2*b+n*c),
                    (5*n*n,s,2*n+1,b+2*n*e),
                    (n*n,t,2*n+2,2*c+2*n*e))
            planes = ((5,b),(2*n,c),(4*n**3,e))
            # Necessary tests from [line,E]; no LP witnesses generated yet.
            lo = max(0, *(B-(k-1)*w for m,w,k,B in rows))
            V = sum(m*w*w for m,w,k,B in rows)
            U = sum(m*C2(w) for m,w,k,B in rows)
            g0 = -sum(m*h**3 for m,h in planes) + sum(
                m*(3*B*w*w-2*(k-1)*w**3) for m,w,k,B in rows)
            f0 = -sum(m*C3(h) for m,h in planes) + sum(
                m*((B+1)*C2(w)-2*(k-1)*C3(w+1)) for m,w,k,B in rows)
            # g=D^3; f=-chi(L_D^{-1}).  Scan ALL a>=lo, using the
            # forward difference f(a+1)-f(a)=C2(a-1)-U for the tail.
            stats[n]["height_vectors"] += 1
            a = lo
            while True:
                f = C3(a-1)-a*U+f0
                g = a**3-3*a*V+g0
                if f < 0:
                    stats[n]["wrong_sign"] += 1
                    if g > 0:
                        stats[n]["both_signs"] += 1
                        if len(examples[n]) < 4:
                            examples[n].append((a,b,c,e,u,v,s,t,g,f))
                if a >= 2 and f >= 0 and C2(a-1) >= U:
                    break
                a += 1

print("cap =",cap,"; columns: n, height vectors, wrong sign (a,vectors), both signs")
for n in N:
    print(n, stats[n]["height_vectors"], stats[n]["wrong_sign"], stats[n]["both_signs"])
    if examples[n]:
        print("  (a,b,c,e,u,v,s,t,D^3,-chi):",examples[n])
```
