```python
from mpmath import iv, mp
from time import monotonic
from pathlib import Path
from shutil import which

n, M = 262400, 16384
print("native options", which("cc"),
      [(h, any((Path(d)/h).is_file() for d in
               ("/usr/include", "/usr/include/x86_64-linux-gnu", "/usr/local/include")))
       for h in ("gmp.h", "mpfr.h", "mpc.h")], flush=True)

# Pilot the outermost retained angle, including all 26 Gessel differences.
# r_j are the sign-adjusted Toeplitz reflection coefficients:
# r_0=1, r_1=I_1/I_0; R_j=D_j/D_{j-1}; R_{j+1}=R_j(1-r_j^2).
iv.prec = 5120
t, T = 128, 3200
start = monotonic()
# At t=128 the half-angle is pi/128. Construct it algebraically.
c = iv.mpf(0)
for _ in range(6):
    c = iv.sqrt((1+c)/2)
u = iv.mpc(c, iv.sqrt(1-c*c))
s = iv.sqrt(n)*u
z = s*s
# Reverse Bessel series. At T the absolute sum of the remaining
# relative terms is <= x/(1-x)<1, x=n/(T+1)^2, for both series.
box = iv.mpc([0,2], [-1,1])
a = b = box
for j in range(T, 0, -1):
    a = 1 + z*a/(j*j)
    b = 1 + z*b/(j*(j+1))
print("Bessel seconds", round(monotonic()-start, 2), flush=True)
old, r, R = iv.mpc(1), s*b/a, a
F = iv.exp(-iv.mpf(n))
def width_bits(w):
    e = max(mp.mpf(w.real.delta.b), mp.mpf(w.imag.delta.b))
    return float(mp.log(e, 2)) if e else float("-inf")
for j in range(1,1041):
    G = F*R
    if j in (1, 512, 1015, 1026, 1040):
        print("j", j, "log2 abs widths r, scaled mass",
              width_bits(r), width_bits(G-F),
              "seconds", round(monotonic()-start, 2), flush=True)
    if j < 1040:
        h = 1-r*r
        R = R*h
        old, r = r, (j*r/s)/h-old
    F = G
```
