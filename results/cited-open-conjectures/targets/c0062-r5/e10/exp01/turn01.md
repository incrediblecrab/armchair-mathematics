```python
from importlib.util import find_spec
from ctypes.util import find_library
from functools import cache
from itertools import product

for name in ("flint", "gmpy2", "numba"):
    print(name, bool(find_spec(name)))
for name in ("flint", "gmp"):
    print("library", name, find_library(name))

@cache
def strips(mu):
    if not mu:
        return ()
    return tuple(tuple(i for i in v if i) for v in
                 product(*(range(b, a+1) for a,b in zip(mu, mu[1:]+(0,))))
                 if v != mu)

for m,s in product((5,6),(4,8)):
    mu=tuple(range(m,1,-1))+(1,)*s
    seen={mu}
    todo=[mu]
    while todo:
        for nu in strips(todo.pop()):
            if nu not in seen:
                seen.add(nu)
                todo.append(nu)
    print("m,s,n,states,nonempty horizontal-strip edges,half-monomials:",
          m,s,sum(mu),len(seen),sum(len(strips(p)) for p in seen),
          sum(1+sum(p)//2 for p in seen))
```

