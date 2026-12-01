```python
from functools import cache
from math import comb, factorial
from sympy.polys.rings import ring
from sympy import ZZ

R, y, n = ring("y,n", ZZ)
q = 2 + y

@cache
def gaussian(j, i):
    if i == 0 or i == j:
        return R.one
    return gaussian(j-1, i-1) + q**i * gaussian(j-1, i)

def accumulate(out, f, gap, weight):
    # Gamma polynomial of 1+x+...+x^gap in symmetric degree gap.
    for k in range(gap//2+1):
        w = weight * ((-1)**k * comb(gap-k, k))
        for i, a in enumerate(f):
            out[i+k] += w*a

@cache
def augmented(j, s):
    if j+s == 0:
        return (R.one,)
    f = [R.zero for _ in range((j+s)//2+1)]
    for i in range(j+1):
        for h in range(s+1):
            gap = j+s-i-h
            if gap:
                w = gaussian(j,i) * (comb(s,h) * (-1)**(gap+1))
                accumulate(f, augmented(i,h), gap, w)
    return tuple(f)

for r in (7,8):
    d = r-1
    scale = factorial(d)
    g = [R.zero for _ in range(4)]
    falling = R.one
    for s in range(d+1):
        for j in range(r-s):
            gap = r-j-s
            w = falling * gaussian(r,j) * ((scale//factorial(s)) * (-1)**(gap+1))
            accumulate(g, augmented(j,s), gap-1, w)
        falling *= n-s
    a,b,c,e = g
    D = b*b*c*c - 4*a*c**3 - 4*b**3*e - 27*a*a*e*e + 18*a*b*c*e
    for label, p, k in zip(("g0","g1","g2","g3","disc"), (*g,D), (1,1,1,1,4)):
        bad = [(m,int(v)) for m,v in p.items() if v < 0]
        const, rem = divmod(int(p.get((0,0),0)), scale**k)
        assert not rem
        print(r, label, "degrees (q-2,n)", tuple(max(m[i] for m in p) for i in (0,1)),
              "nonzero terms", len(p), "negative terms", len(bad),
              "unscaled value at (q,n)=(2,0)", const,
              "first negative term if any", bad[:1], flush=True)
    spec = [sum(int(v) for (i,j),v in p.items() if i == 0)//scale for p in g]
    assert spec == {7:[4161536,49125504,76272520,9867772],
                    8:[534773760,8324257792,20691089568,7794788952]}[r]
```
