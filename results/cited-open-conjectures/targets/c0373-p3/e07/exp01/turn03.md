```python
from pathlib import Path
from math import factorial
from fractions import Fraction
from time import monotonic
import json, sys

work = Path("lis_window_2ht4lq7u")
src = work / "sample.py"
text = src.read_text()
# t_j/sqrt(n) has order 2q; its square is the q-point Fourier root.
text = text.replace("range(q.bit_length()-2)", "range(q.bit_length()-3)")
src.write_text(text)
sys.path.insert(0, str(work.resolve()))
from sample import sample, setup, ipow, S

def ceildiv(x, y):
    return -((-x)//y)

def masses(m):
    n = m**6
    q = {4:1024, 5:2048}[m]
    J = 82
    scale = 1 << S
    H = (8*m*m-1).bit_length()
    low, high = 2*m**3-2*m-H-1, 2*m**3+6*m+H+1
    # By the unitary integral, |D_k(t)| <= exp((Re t)^2).
    # Stirling gives n! exp(n)/n^n < 4 sqrt(n).
    # sin(pi*j/q) >= 3*(J+1)/q for J<j<=q/2 by concavity
    # on [0,pi/8], followed by monotonicity on [pi/8,pi/2].
    assert 8*(J+1) <= q
    B = 9*n*(J+1)**2//q**2
    assert (8*m**3)*scale < 1 << B
    # Discarded Fourier samples therefore cost < 1 scaled unit
    # in the average. Alias terms are nonnegative, bounded using
    # 0 <= P_{d,k}/d! <= 1 on both sides of d=n.
    f = factorial(n)
    plus = Fraction(n**q*f, factorial(n+q))
    minus = Fraction(f, factorial(n-q)*n**q)
    assert 2*n**q < (n+q+1)**q and 2*(n-q)**q < n**q
    alias = 2*(plus+minus)*scale
    A = ceildiv(alias.numerator, alias.denominator)
    u, v = [0]*(high-low+1), [0]*(high-low+1)
    used = {}
    start = monotonic()
    for j in range(J+1):
        for p in ([1600,2200,3200] if m==4 else [3200,4200,5600]):
            if j == 0:
                root = setup(m,p)[4]
                z = ipow(root,q)
                assert -1 in z.real and 0 in z.imag
            try:
                vals = sample(m,j,p)
            except (ValueError, ZeroDivisionError, OverflowError):
                continue
            assert len(vals) == len(u)
            if all(0 <= b-a <= 4 for a,b in vals):
                break
        else:
            raise ArithmeticError(("sample unresolved",m,j))
        used[p] = used.get(p,0)+1
        w = 1 if j == 0 else 2
        for i,(a,b) in enumerate(vals):
            u[i] += w*a
            v[i] += w*b
    arr = [(x//q-1-A, ceildiv(y,q)+1) for x,y in zip(u,v)]
    assert all(0 < a <= b <= scale for a,b in arr)
    (work / f"mass{m}.json").write_text(json.dumps(arr))
    print("n, input, alias-ceiling in 2^-200 units, max width, precisions, seconds:",
          n,(low,high),A,max(b-a for a,b in arr),used,round(monotonic()-start,1),flush=True)
    return low,arr

def ratios(m,low,arr):
    H = (8*m*m-1).bit_length()
    k0,k1 = 2*m**3-2*m,2*m**3+6*m
    for h in range(H+1):
        def bounds(k):
            (al,au),(bl,bu),(cl,cu) = arr[k-low-1:k-low+2]
            return bl*bl,au*cu,bu*bu,al*cl
        out = []
        for parity in (0,1):
            ks = list(range(k0+((parity-k0)%2),k1+1,2))
            r = {k:bounds(k) for k in ks}
            win = min(ks, key=lambda k: 10**20*r[k][0]//r[k][1])
            l,d,u,e = r[win]
            assert all(u*r[k][1] < e*r[k][0] for k in ks if k!=win)
            floors = (10**12*l//d,10**12*u//e)
            out.append((win,*floors))
        print("n,h,(even k,floors),(odd k,floors):",m**6,h,*out,flush=True)
        if h < H:
            arr = [(b[0]**2-a[1]*c[1],b[1]**2-a[0]*c[0])
                   for a,b,c in zip(arr,arr[1:],arr[2:])]
            assert all(0<a<=b for a,b in arr), ("sign unresolved",m,h+1)
            low += 1

for m in (4,5):
    low,arr = masses(m)
    ratios(m,low,arr)
```
