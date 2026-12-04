```python
import importlib.util
import math
import numpy as np
import mpmath as mp
from scipy.special import bernoulli

# Scout unit-height rectangles. These comparisons select a box; they are not certificates.
X, K = 256, 8
sigma = np.linspace(3/4, 7/8, 9)
t = np.arange(100*32, 129*32 + 1) / 32
s = sigma[:, None] + 1j*t[None, :]
logn = np.log(np.arange(1, X))
z = np.exp(-sigma[:, None]*logn) @ np.exp(-1j*logn[:, None]*t)
u = np.exp(-s*np.log(X))
z += u*(X/(s-1) + 0.5)
rising = s/X
B = bernoulli(2*K)
for k in range(1, K+1):
    z += u*rising*(B[2*k]/math.factorial(2*k))
    rising *= ((s+2*k-1)/X)*((s+2*k)/X)

boxes = []
for T in range(100, 129):
    i = 32*(T-100)
    a = abs(z[:, i:i+33])
    edge = min(a[0].min(), a[-1].min(), a[:, 0].min(), a[:, -1].min())
    inside = a[1:-1, 1:-1].min()
    boxes.append((edge, inside, T))
edge, inside, T = min(boxes)
print("scout boxes, sampled strict gaps:", len(boxes), sum(v < e for e,v,_ in boxes))
print("weakest sampled frontier: T, edge, interior:", T, edge, inside)
print("smallest sampled interior/frontier ratio:", min((v/e,h) for e,v,h in boxes))
print("python-flint available:", importlib.util.find_spec("flint") is not None)

# Pilot an explicit rational interpolant, not an assumed bounded exact-match fit.
# w=(s-p*)/(s+conj(p*)-1); D=prod(1-conj(u_j)w); deg(P)<N;
# P(u_j)=f(p_j)D(u_j). The disk Cauchy residual is <=4|B(w)|/(1-|w|).
mp.mp.dps = 150
N = 64
pc = mp.mpc(2, T+0.5)
p = [pc + mp.j*(mp.mpf(j)/N - mp.mpf(1)/2) for j in range(N)]
coord = lambda s: (s-pc)/(s+pc.conjugate()-1)
u = list(map(coord, p))
D = [mp.mpc(1)]
for v in u:
    D = [a-v.conjugate()*b for a,b in zip(D+[0], [0]+D)]
at = lambda c,w: mp.polyval(c[::-1], w)
v = [(a-1)*mp.zeta(a)/a**2 * at(D,w) for a,w in zip(p,u)]
dd = []
for k in range(N):
    dd.append(v[0])
    v = [(v[j+1]-v[j])/(u[j+k+1]-u[j]) for j in range(len(v)-1)]
P = [dd[-1]]
for j in reversed(range(N-1)):
    P = [a-u[j]*b for a,b in zip([0]+P,P+[0])]
    P[0] += dd[j]

def recovered(s):
    w = coord(s)
    return s**2/(s-1)*at(P,w)/at(D,w)

factor = mp.sqrt(mp.mpf(41)/65)
amp = sum(1/mp.fprod(abs((a-b)/(1-b.conjugate()*a)) for l,b in enumerate(u) if l!=j)
          for j,a in enumerate(u))/(1-factor)
print("N, uniform analytic f-tail upper estimate, log10 sample-error multiplier:",
      N, mp.nstr(4*factor**N/(1-factor),10), mp.nstr(mp.log10(amp),10))
print("max |P coefficient|, max |D coefficient|:",
      mp.nstr(max(map(abs,P)),10), mp.nstr(max(map(abs,D)),10))
for x,y in [(3/4,T), (3/4,T+0.5), (13/16,T+0.5), (7/8,T+1)]:
    a = mp.mpc(x,y)
    print("s, |interpolated zeta|, absolute cross-check error:",
          a, mp.nstr(abs(recovered(a)),12), mp.nstr(abs(recovered(a)-mp.zeta(a)),5))
```
