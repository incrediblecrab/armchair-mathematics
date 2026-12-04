```python
import mpmath as mp
mp.mp.dps = 240

# First pass: scout margins; these floating-point values are not certificates.
U = mp.log(2*mp.pi) - mp.euler
N = 96
nodes, coeff = [], []
def evaluate(w):
    I, B = mp.mpc(0), mp.mpc(1)
    for a, d in zip(nodes, coeff):
        I += d*B/(1-a*w)
        B *= (w-a)/(1-a*w)
    return I, B

energy = mp.mpf(0)
for j in range(N+1):
    a = 0 if j == 0 else 1 - 1/mp.mpf(2*j)
    y = 1 if j == 0 else a*mp.zeta(2*j)
    I, B = evaluate(a)
    d = ((y-I)/B).real*(1-a*a)
    energy += d*d/(1-a*a)
    nodes.append(a)
    coeff.append(d)
    if j in (1, 8, 24, 48, 96):
        print("even anchors:", j, "unused energy:", mp.nstr(U-energy,9))
        for sig in ("0.625","0.75","0.875"):
            row = []
            for t in (3,5,7,9,10,12,14,16,18,20,25,30):
                s = mp.mpc(sig,t)
                w = 1-1/s
                I,B = evaluate(w)
                err = abs(B)*mp.sqrt((U-energy)/(1-abs(w)**2))
                row.append(mp.nstr(abs(I)-err,4))
            print(sig, " ".join(row))
```
