```python
from math import comb, factorial
from fractions import Fraction
from collections import Counter

def prefix_pfaffians(a):
    # Fraction-free Pfaffian elimination; each pivot is a leading Pfaffian.
    prev = 1
    for k in range(0, len(a) - 1, 2):
        u, v = a[k:k+2]
        pivot = u[k+1]
        assert pivot > 0
        yield pivot
        for i in range(k+2, len(a)):
            row, ui, vi = a[i], u[i], v[i]
            for j in range(i+1, len(a)):
                row[j] = (pivot*row[j] - ui*v[j] + vi*u[j]) // prev
        prev = pivot

def straight_counts(N, max_t):
    # Diagonal slices of a decreasing filling interlace. Reversing the
    # slices gives an SSYT on [N] of shape nu inside (t-1)^h.
    # Its Weyl dimension is the minor with rows N-h,...,N-1 of
    # M[k,y]=binom(y,k), at columns y_j=N-h+j-1+nu_{h+1-j}.
    # Summing these minors over y_1<...<y_h gives the Pfaffians below.
    b = N-2
    sums = [0]*b
    a = [[0]*b for _ in range(b)]
    counts = {h: [0] for h in range(4,b+1)}
    for y in range(N+max_t-1):
        col = [comb(y,k) for k in range(N-1,1,-1)]
        for i in range(b):
            for j in range(i+1,b):
                a[i][j] += sums[j]*col[i] - sums[i]*col[j]
        sums = [s+c for s,c in zip(sums,col)]
        t = y-N+2
        if t < 1:
            continue
        even = [r[:] for r in a]
        odd = [[0]+sums] + [[0]+r for r in a]
        for parity, mat in ((0,even),(1,odd)):
            for idx,val in enumerate(prefix_pfaffians(mat),1):
                h = 2*idx-parity
                if h in counts:
                    counts[h].append(val)
                    if t == 1:
                        assert val == 1
                    if t == 2:
                        assert val == sum(comb(N,i) for i in range(h+1))
    return counts

def scaled_quotient(value, t, H, scale):
    v,r = divmod(scale*value, factorial(t+H-1)//factorial(t-1))
    assert r == 0
    return v

def times_linear(p, c):
    return [c*p[0]] + [x+c*y for x,y in zip(p,p[1:])] + [p[-1]]

def interpolate_integers(values):
    # The input is sampled at 1,2,... and is known to be in Z[t].
    diff, newton = values, []
    for k in range(len(values)):
        a,r = divmod(diff[0],factorial(k))
        assert not r
        newton.append(a)
        diff = [y-x for x,y in zip(diff,diff[1:])]
    p = [newton[-1]]
    for k in range(len(newton)-2,-1,-1):
        p = times_linear(p,-k-1)
        p[0] += newton[k]
    return p

def eval_poly(p,t):
    v = 0
    for c in reversed(p):
        v = t*v+c
    return v

records, patterns = {}, Counter()
bad, zero, num_coeff = [], 0, 0
for N in range(13,25):
    ds = {h: h*N-h*(h-1)//2-(N+h-1) for h in range(4,N-1)}
    counts = straight_counts(N, max(ds.values())+2)
    for h,d in ds.items():
        H, D = N+h-1, d+1
        m = H+d
        f = counts[h]
        scale = factorial(m)
        samples = [scaled_quotient(f[t],t,H,scale) for t in range(1,D+1)]
        G = []
        for j in range(4):
            # Lagrange evaluation at -j from the D consecutive samples.
            v = sum((-1)**(i-1)*comb(j+i-1,j)*comb(j+D,D-i)*s
                    for i,s in enumerate(samples,1))
            G.append(Fraction(v,scale))
        patterns[tuple((x>0)-(x<0) for x in G)] += 1
        terms = [comb(3,j)*factorial(j)*factorial(H-1-j)*g
                 for j,g in enumerate(G)]
        ell = sum(terms)
        records[N,h] = (ell, tuple(G), ell/sum(map(abs,terms)))

        # Independently interpolate the entire target after taking the
        # three backward differences. It has degree m-3, and removing
        # the endpoints leaves a chain of H-3 cells, giving H-3 roots.
        def skew(t):
            return sum((-1)**j*comb(3,j)*(f[t-j] if t-j >= 1 else 0)
                       for j in range(4))
        skew_scale = factorial(m-3)
        q = interpolate_integers([scaled_quotient(skew(t),t,H-3,skew_scale)
                                  for t in range(1,D+1)])
        assert eval_poly(q,D+1) == scaled_quotient(skew(D+1),D+1,H-3,skew_scale)
        p = q
        for j in range(H-3):
            p = times_linear(p,j)
        assert len(p)==m-2 and p[0]==0 and Fraction(p[1],skew_scale)==ell
        num_coeff += len(p)-1
        zero += p[1:].count(0)
        for k,c in enumerate(p):
            if c < 0:
                bad.append((N,h,k,Fraction(c,skew_scale)))
    print("finished N =",N,flush=True)

print("pairs, positive-degree coefficients, zeros, negatives:",
      len(records),num_coeff,zero,len(bad))
print("G sign patterns (0,-1,-2,-3):",dict(patterns))
for name,key in (("minimum linear",min(records,key=lambda k:records[k][0])),
                 ("maximum linear",max(records,key=lambda k:records[k][0])),
                 ("least signed/absolute ratio",min(records,key=lambda k:records[k][2])),
                 ("first case",(13,4))):
    print(name,key,"linear =",records[key][0],"ratio =",records[key][2])
    if name=="first case":
        print("G(0),G(-1),G(-2),G(-3) =",*[str(x) for x in records[key][1]])
print("strictly decreasing linear coefficient with h at fixed N:",
      sum(all(records[N,h][0]>records[N,h+1][0] for h in range(4,N-2))
          for N in range(13,25)), "of 12 widths")
if bad:
    print("first negative (N,h,power,coefficient):",bad[0])
```
