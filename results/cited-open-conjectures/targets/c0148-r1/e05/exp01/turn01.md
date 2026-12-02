```python
from pathlib import Path
from math import factorial

def parts(n, cap=None):
    if n == 0:
        yield ()
    else:
        for a in range(min(n, cap if cap is not None else n), 0, -1):
            for rest in parts(n-a, a):
                yield (a,) + rest

prior = {(3,3,2), (4,3,1), (4,3,2)}
def pending(mu):
    return mu[0] >= 3 and len(mu) >= 2 and mu[1] >= 2 and mu not in prior
def bounds(mu):
    return sum(a*(a-1)//2 for a in mu), sum(i*a for i,a in enumerate(mu, 1))

print("Local reconstruction/code artifacts:", sorted(str(p) for p in Path.cwd().glob("*")
      if p.suffix in {".npz",".npy",".pkl",".json",".gz",".py",".sage"}))
print("n, uncertified shapes, intermediate (mu,m) pairs, maximum (D,B), signed CRT bits:")
for n in range(1,13):
    shapes = [mu for mu in parts(n) if pending(mu)]
    if shapes:
        db = list(map(bounds, shapes))
        print(n, len(shapes), sum(max(0,d-3) for d,b in db),
              (max(d for d,b in db),max(b for d,b in db)),
              (2**(n+1)*factorial(n)**2).bit_length())
print("First tail shape:", (3,3,2,1), bounds((3,3,2,1)))
```
