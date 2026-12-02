```python
import ctypes.util, importlib.util, math, os, platform, shutil, tempfile, time
import numpy as np

work = tempfile.mkdtemp(prefix="gessel-flanks-")
print("workspace", work, "architecture", platform.machine(), flush=True)
print("libraries", {s: ctypes.util.find_library(s) for s in ("flint", "gmp", "ntl")},
      "modules", {s: bool(importlib.util.find_spec(s)) for s in ("flint", "gmpy2", "numba")},
      "compiler", shutil.which("c++"), flush=True)

# Gessel's Toeplitz minors satisfy
# D[k-1] D[k+1] = D[k] (z D[k]')' - z (D[k]')^2, z=x^2.
# This reference implementation uses exact int64 dot products modulo 65537.
def reference(rows, kmax, prime=65537):
    N = max(rows) + kmax
    assert (N+1)*(prime-1)**2 < 2**63
    ix = np.arange(N+1, dtype=np.int64)
    facts = [1]
    for i in range(1, N+1):
        facts.append(facts[-1]*i % prime)
    prev = np.zeros(N+1, dtype=np.int64)
    prev[0] = 1
    cur = np.array([pow(f*f, -1, prime) for f in facts], dtype=np.int64)
    ans = {n: [0] for n in rows}
    for k in range(1, kmax+1):
        for n in rows:
            ans[n].append(int(cur[n])*facts[n]**2 % prime)
        if k == kmax:
            break
        m = len(cur)-1
        i = ix[1:m+1]
        d = i*cur[1:] % prime
        rhs = np.convolve(i*d % prime, cur[:m])[:m].copy()
        rhs[1:] -= np.convolve(d, d)[:m-1]
        rhs %= prime
        q = np.empty(m, dtype=np.int64)
        rev = prev[:m][::-1].copy()
        for h in range(m):
            q[h] = (rhs[h] - q[:h] @ rev[m-1-h:m-1]) % prime
        prev, cur = cur, q
    return {n: [(b-a) % prime for a,b in zip(u,u[1:])] for n,u in ans.items()}

assert reference([8], 8)[8] == [1,1429,14337,17557,6105,841,49,1]
for rows, centers, kmax in [
    ([1314,1324], [[66,67,78,79],[62,63,82,83]], 96),
    ([4096,4112,4128,4144], [[112,113,144,145]]*4, 154)
]:
    start = time.monotonic()
    out = reference(rows, kmax)
    for n, sites in zip(rows, centers):
        print("P modulo 65537", n, [(k,out[n][k-1]) for k in sites], flush=True)
    print("reference seconds", round(time.monotonic()-start,2), flush=True)
```
