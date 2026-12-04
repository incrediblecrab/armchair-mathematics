```python
from math import comb
from sympy import Poly, symbols

x, y, u = symbols("x y u")

def hull(points):
    def cross(a, b, c):
        return (b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0])
    def chain(pts):
        out = []
        for v in pts:
            while len(out) >= 2 and cross(out[-2], out[-1], v) <= 0:
                out.pop()
            out.append(v)
        return out
    pts = sorted(set(points))
    return chain(pts)[:-1] + chain(reversed(pts))[:-1]

# T=x*u-y**d, W=y+x*T, x*F=T+W**d.  Independent quotient
# parametrization: y=w+x*w**d, u=w**d*Delta(w,y), where
# (w-y)*Delta(w,y)=w**d-y**d.  The inverse parameters are x,W.
tot_terms = tot_full = tot_hits = 0
for d in range(2, 21):
    T = Poly(x*u-y**d, x,y,u)
    W = Poly(y, x,y,u) + Poly(x, x,y,u)*T
    F = (T + W**d).exquo(Poly(x, x,y,u))
    coeffs = F.as_dict()
    def exponent(j, k):
        return (j-1+k, d+(d-1)*j-d*k, k)
    predicted = {exponent(0, 1): 1}
    for j in range(1, d+1):
        for k in range(j+1):
            predicted[exponent(j,k)] = comb(d,j)*comb(j,k)*(-1)**(j-k)
    assert coeffs == predicted
    # Inverse of the affine exponent parametrization on this plane.
    projected = [(a+1-k, k) for a,b,k in coeffs]
    corners = hull(projected)
    assert set(corners) == {(0,1),(1,0),(d,0),(d,d)}
    vertices = [exponent(*v) for v in corners]
    full = sum(min(e) > 0 for e in coeffs)
    hits = sum(min(e) > 0 for e in vertices)
    tot_terms += len(coeffs)
    tot_full += full
    tot_hits += hits
    if d in (2, 5, 10, 20):
        print(f"d={d}: {len(coeffs)} terms, {full} full support, vertices={vertices}")
print(f"19 certified quotients: {tot_terms} terms, {tot_full} full support, "
      f"{tot_hits} strictly exposed full-support terms (arbitrary signed weights).")
```
