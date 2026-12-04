```python
import numpy as np
from scipy.optimize import linprog
from math import factorial
from sympy import bernoulli

# Fit Q directly to minimize sup |QF-1|. The coefficient l1 constraint
# guarantees that every rationalized candidate is zero-free on the unit disk.
theta = np.unique(np.r_[0., np.geomspace(1e-5, .4, 8000), np.linspace(.4,np.pi,2500)])
def filled(w):
    s = 1/(1-w)
    h = w.copy()
    mask = s.real < 55                 # exploratory; the discarded zeta tail is tiny here
    v, x = w[mask], s[mask]
    L = 100
    V = np.exp(-x*np.log(L))
    H = (1-v)*L*V + v*V/2
    for n in range(1,L):
        H += v*np.exp(-x*np.log(n))
    A = V*x/L
    for k in range(1,13):
        H += v*float(bernoulli(2*k)/factorial(2*k))*A
        A *= ((x+2*k-1)/L)*((x+2*k)/L)
    h[mask] = H
    return h

def fit(r,d):
    w = r*np.exp(1j*theta)
    f = filled(w)
    B = f[:,None]*w[:,None]**np.arange(1,d+1)
    # A cutting-plane minimax fit; Q=1+sum (p_j-m_j)w^j.
    A = [np.r_[np.ones(2*d),0.]]
    b = [.98]
    e = f-1
    t = 0.
    for step in range(60):
        # Add support directions for well-separated near-worst local maxima.
        peak = np.flatnonzero((abs(e)>=np.r_[0,abs(e[:-1])]) &
                              (abs(e)>=np.r_[abs(e[1:]),0]))
        peak = peak[np.argsort(-abs(e[peak]))[:30]]
        for j in peak:
            phase = np.conj(e[j])/max(abs(e[j]),1e-100)
            v = (phase*B[j]).real
            A.append(np.r_[v,-v,-1.])
            b.append(-(phase*(f[j]-1)).real)
        lp = linprog(np.r_[np.zeros(2*d),1.], A_ub=np.asarray(A), b_ub=b,
                     bounds=(0,None),method="highs")
        assert lp.success,lp.message
        q = lp.x[:d]-lp.x[d:2*d]
        t = lp.x[-1]
        e = f*np.polynomial.polynomial.polyval(w,np.r_[1,q])-1
        if max(abs(e))-t<.0002 or (step>=3 and max(abs(e))<.96):
            break
    nums = np.rint(100000*q).astype(int)
    e = f*np.polynomial.polynomial.polyval(w,np.r_[1,nums/100000])-1
    return max(abs(e)),sum(abs(nums)),[(i+1,int(x)) for i,x in enumerate(nums) if x]

for r in [.9999,.9995,.999]:
    for d in [8,16,32,64]:
        err,l1,coeff = fit(r,d)
        print("r,deg,sampled sup, l1 numerator:",r,d,round(err,8),l1)
        if err<.98:
            print("candidate q_j in units 1/100000:",coeff)
            break
```
