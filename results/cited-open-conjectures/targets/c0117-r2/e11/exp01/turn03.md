```python
from pathlib import Path
from concurrent.futures import ThreadPoolExecutor
from array import array
from math import comb, factorial, prod
import shutil, subprocess, time

w = Path("lis3240_work")
primes = list(map(int, (w / "primes.txt").read_text().split()))
N, K = 3241, 96
grid_bytes = 4 * (N + 1) * K
assert prod(primes) > factorial(N)
assert shutil.disk_usage(w).free > len(primes) * grid_bytes + 100_000_000

def generate(bounds):
    lo, hi = bounds
    subprocess.run([str(w / "rows"), str(w), str(lo), str(hi)], check=True)

t = time.monotonic()
mid = len(primes) // 2
with ThreadPoolExecutor(max_workers=2) as pool:
    list(pool.map(generate, [(0, mid), (mid, len(primes))]))
assert all((w / f"r{i}.bin").stat().st_size == grid_bytes for i in range(len(primes)))
print("Complete residue grids:", len(primes), "shape:", (K, N + 1),
      "elapsed seconds:", round(time.monotonic() - t, 2))

def residue(i, s, k):
    with (w / f"r{i}.bin").open("rb") as f:
        f.seek(4 * ((k - 1) * (N + 1) + s))
        a = array("I")
        a.fromfile(f, 1)
        return a[0]

def stable(s, a):
    assert s >= 2*a
    return sum((-1)**(a-j) * factorial(j) * comb(s, j)**2
               * comb(2*s-2*j-1, a-j) for j in range(a+1))

tests = [(s, k, stable(s, s-k)) for s, k in
         [(96, 95), (123, 80), (159, 81), (190, 96)]]
tests += [(N, 2, comb(2*N, N)//(N+1)-1)]
for i in (0, mid, len(primes)-1):
    for s, k, val in tests:
        assert residue(i, s, k) == val % primes[i], (i, s, k)
print("Independent Catalan/stable-deficit residue checks passed:", 3*len(tests))
print("GMP compiler probe:", subprocess.run(
    ["g++", "-x", "c++", "-", "-lgmp", "-o", str(w/"gmp_probe")],
    input="#include <gmp.h>\nint main(){mpz_t z;mpz_init(z);mpz_clear(z);}\n",
    text=True, capture_output=True).returncode)
```
