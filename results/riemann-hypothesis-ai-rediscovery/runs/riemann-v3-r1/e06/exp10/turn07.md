```python
from fractions import Fraction as F

B = [(F(l, 10**36), F(h, 10**36)) for l,h in [
    (23104993115418970788933810430339006,23104993115418970788933810430339022),
    (37172599285269686164866262471725,37172599285269686164866262471756),
    (144173931400973279695381556072,144173931400973279695381556118),
    (663031680252990869873272051,663031680252990869873272113),
    (3213664150616601216102078,3213664150616601216102155),
    (15876934514910153518937,15876934514910153519029),
    (79033257240467379058,79033257240467379164)]]

def ceil(q): return -((-q.numerator)//q.denominator)
def show(label, l, h, k):
    print(f"{label}: [{(l*10**k)//1}, {ceil(h*10**k)}] / 10^{k}")

def determinant(s,t):
    a,b = -(s*s + t*t), (s*t)**2
    c = [1, 2*a, a*a + 2*b, 2*a*b, b*b]
    f = []
    for j in range(3):
        terms = [(v*B[j+i][0], v*B[j+i][1]) for i,v in enumerate(c)]
        f.append((sum(map(min,terms)), sum(map(max,terms))))
    (l0,h0),(l1,h1),(l2,h2) = f
    assert min(l0,l1,l2) > 0
    return l0*l2-h1*h1, h0*h2-l1*l1

t1,t2 = F(971330915547,2**36), F(1718733045626,2**36)
r = F(1,8192)
for i,t in enumerate((t1,t2),1):
    show(f"endpoint {i} height disk projected to Im", t-r,t+r,6)
    xl,xh = 1/(t+r)**2, 1/(t-r)**2
    # Each affine factor has maximum absolute value at an endpoint.
    w = max(abs(1-t1*t1*x) for x in (xl,xh))**2 * max(abs(1-t2*t2*x) for x in (xl,xh))**2
    show(f"endpoint {i}: upper bound on p(x)^2 throughout line-height interval",0,w,15)
    show(f"endpoint {i}: upper bound on x*p(x)^2",0,xh*w,18)

show("D for specified endpoint centers",*determinant(t1,t2),27)
# The specified second endpoint is near 25.01086, not 21.02204.
# Check the alternative literal second-height filter without asserting any exact zero.
t_alt = F(21022039639,10**9)
show("D using t1 and 21.022039639",*determinant(t1,t_alt),27)
```
