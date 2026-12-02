```python
import ctypes.util
import importlib.util
import math
import os
import platform
import shutil
import sys
import sysconfig

p = 2
m = 2**p
n = m**6 + m**3//2
d = 2*p + 4
# Test 2 sqrt(n) + m/8 <= k <= 2 sqrt(n) + 5m/8 by squaring.
band = [k for k in range(math.isqrt(4*n), math.isqrt(4*n)+m+2)
        if 8*k-m >= 0 and (8*k-m)**2 >= 256*n
        and (8*k-5*m < 0 or (8*k-5*m)**2 <= 256*n)]
print("p,m,n,depth,band,stencil =", p,m,n,d,band,(band[0]-d,band[-1]+d))
print("bits sufficient for exact CRT reconstruction:", math.factorial(n).bit_length())
print("architecture:", platform.machine(), "python:", sys.version.split()[0])
print("packages:", {s: bool(importlib.util.find_spec(s)) for s in
                    ("flint","gmpy2","numba","Cython","sage","cffi")})
print("libraries:", {s: ctypes.util.find_library(s) for s in
                     ("flint","gmp","gmpxx","ntl","pari","fftw3","mpfr")})
print("compilers:", {s: shutil.which(s) for s in ("g++","clang++","gcc")})
print("headers:", {s: os.path.exists(s) for s in
                   ("/usr/include/flint/flint.h","/usr/include/gmpxx.h",
                    "/usr/include/x86_64-linux-gnu/gmp.h",
                    sysconfig.get_paths()["include"]+"/Python.h")})
print("CPU quota:", open("/sys/fs/cgroup/cpu.max").read().strip()
      if os.path.isfile("/sys/fs/cgroup/cpu.max") else "unavailable")
```
