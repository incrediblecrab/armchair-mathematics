```python
import numpy as np
import mpmath as mp
from functools import lru_cache
from scipy.special import loggamma, digamma
from sympy import integer_nthroot, primerange

mp.mp.dps = 22
pi = np.pi
lp = np.log(pi)

def theta(t):
    return loggamma(0.25 + 0.5j*t).imag - 0.5*t*lp

def theta_prime(t):
    return 0.5*(digamma(0.25 + 0.5j*t).real - lp)

# Riemann–Siegel main sum plus its first correction; not interval arithmetic.
def hardy(t):
    t = np.asarray(t, dtype=float)
    out = np.empty_like(t)
    width = max(16, 160000 // (1 + int(np.sqrt(t.max()/(2*pi)))))
    for i in range(0, len(t), width):
        v = t[i:i+width]
        q = np.sqrt(v/(2*pi))
        m = np.floor(q).astype(int)
        u = q-m
        n = np.arange(1, m.max()+1)
        main = 2*np.sum(np.cos(theta(v)[:, None] - v[:, None]*np.log(n))
                        * (n <= m[:, None]) / np.sqrt(n), axis=1)
        left = u <= 0.5
        d = np.where(left, u-0.25, u-0.75)
        e = np.where(left, 0.75-u, u-0.25)
        C = e*np.sinc(2*(u-0.25)*(u-0.75))/np.sinc(2*d)
        out[i:i+width] = main + np.where(m % 2, 1, -1)*C/np.sqrt(q)
    return out

@lru_cache(None)
def count(t):
    return int(mp.nzeros(t))

def bracket(a, b, N):
    for mesh in (16, 40):
        grid = np.linspace(a, b, mesh*N+2)
        sg = np.sign(hardy(grid))
        ix = np.flatnonzero(sg[:-1] != sg[1:])
        if len(ix) == N:
            break
    lo, hi, sl = grid[ix], grid[ix+1], sg[ix]
    for _ in range(17):
        mid = (lo+hi)/2
        same = np.sign(hardy(mid)) == sl
        lo, hi = np.where(same, mid, lo), np.where(same, hi, mid)
    return (lo+hi)/2, sg[0]

nodes, weights = np.polynomial.legendre.leggauss(12)

def band(a, b):
    N = count(b) - count(a)
    r, s0 = bracket(a, b, N)
    endpoint = np.r_[float(a), r, float(b)]
    sign = s0 * (-1.)**np.arange(len(r)+1)
    H = b-a
    taper = H/32
    primes = np.array(list(primerange(2, int(integer_nthroot(a, 8)[0])+1)),
                      dtype=float)

    def cutoff(t):
        v = np.minimum(t-a, b-t)/taper
        arg = pi*np.minimum(v, 1)
        return (1-np.cos(arg))/2, np.where(v<1, (pi/(2*taper))*np.sin(arg)*
                                           np.where(t<(a+b)/2, 1., -1.), 0.)

    def phase(t):
        arg = t[:, None]*np.log(primes)
        return (-np.sum(np.sin(arg)/np.sqrt(primes), axis=1),
                -np.sum(np.cos(arg)*(np.log(primes)/np.sqrt(primes)), axis=1))

    # Parts: cutoff-weighted phase correlation, theta', P', and cutoff derivative.
    vals = np.zeros(4)
    for i in range(0, len(sign), 512):
        left, right = endpoint[i:i+512], endpoint[i+1:i+513]
        left = left[:len(right)]
        h = (right-left)/2
        t = ((left+h)[:, None]+h[:, None]*nodes).ravel()
        w = (sign[i:i+len(h), None]*h[:, None]*weights).ravel()
        phi, dphi = cutoff(t)
        P, D = phase(t)
        arg = theta(t)+P
        c = phi*np.cos(arg)
        vals += [np.sum(w*c), np.sum(w*c*theta_prime(t)),
                 np.sum(w*c*D), np.sum(w*dphi*np.sin(arg))]

    # Independent quadrature check: the full derivative telescopes at the jumps.
    phi = cutoff(r)[0]
    P = phase(r)[0]
    jump = 2*np.sum(sign[:-1]*phi*np.sin(theta(r)+P))
    null = 2*np.sum(sign[:-1]*phi*np.sin(theta(r)))
    # Spot-check the RS zero locations with mpmath's separate implementation.
    check = max(abs(float(mp.siegelz(float(r[i]))))
                for i in [len(r)//5, len(r)//2, 4*len(r)//5])
    total = sum(vals[1:])/N
    print(f"{a:9d} {b:9d} {len(primes):2d} {len(r):6d}/{N:<6d} "
          f"{vals[0]/(H-taper):+.5f} {vals[1]/N:+.5f} {vals[2]/N:+.5f} "
          f"{vals[3]/N:+.5f} {total:+.5f} {null/N:+.5f} "
          f"{abs(total-jump/N):.1e} {check:.1e}", flush=True)

print("        a         b #p  flips/N       corr    theta'/N     P'/N    cut'/N"
      "   total/N   noP/N  quad-gap max|Z(r)|", flush=True)
for k in range(8, 16):
    band(2**k, 2**(k+1))
for k in (20, 24):
    band(2**k, 2**k+1024)
```
