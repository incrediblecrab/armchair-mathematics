```python
from math import gcd, isqrt
from fractions import Fraction
from shutil import which
from ctypes.util import find_library
from importlib.util import find_spec
import ast
import subprocess

ks = (13, 29, 61, 109)
seeds = {}
for k in ks:
    for x in range(1, 17):
        for y in range(1, 5):
            d = x**4 - k*y**4
            if gcd(x, k*y) == 1 and 0 < abs(d) <= 512 and isqrt(abs(d))**2 != abs(d):
                seeds.setdefault((k, d), set()).add((x, y))
    print("SEEDS", k, sorted((d, sorted(v)) for (j, d), v in seeds.items() if j == k), flush=True)

def inspect(k, d, raw):
    sol = {tuple(map(int, row)) for row in raw}
    assert seeds[k, d] <= sol
    assert all(p**4 - k*q**4 == d for p, q in sol)
    positive = sorted((p, q) for p, q in sol if p > 0 and q > 0 and gcd(p, k*q) == 1)
    print("SOLVED", k, d, "signed_count", len(sol), "positive_primitive", positive)
    for p, q in positive:
        if q < 2:
            continue
        M, C = sorted((p**4, k*q**4))
        P = abs(d)*p*k*q
        print("SCORE", (k, d, p, q), "M,P", M, P,
              "Rmin,Rmax", str(Fraction(M*M, P**3)), str(Fraction(C*C, P**3)))
        if M*M > P**3:
            L, T, U = (2*p*q-1)**4, k*(2*q*q)**4, (2*p*q+1)**4
            assert L < T < U and isqrt(isqrt(k))**4 != k
            print("WIN", (4, k, p, q, d, M, P), "difference", M*M-P**3, "Legendre", (L, T, U))

gp = which("gp") or which("pari-gp")
cypari = find_spec("cypari2") is not None
sage = which("sage")
lib = find_library("pari")
print("BACKENDS", {"gp": gp, "cypari2": cypari, "sage": sage, "libpari": lib}, flush=True)
if gp or cypari or sage or lib:
    if not (gp or sage) and cypari:
        from cypari2 import Pari
        pari = Pari()
        pari.allocatemem(64000000, silent=True)
    elif not (gp or sage):
        import ctypes as ct
        pari = ct.CDLL(lib)
        pari.pari_init.argtypes = [ct.c_size_t, ct.c_ulong]
        pari.pari_init(64000000, 500000)
        pari.gp_read_str.argtypes = [ct.c_char_p]
        pari.gp_read_str.restype = ct.c_void_p
        pari.GENtostr.argtypes = [ct.c_void_p]
        pari.GENtostr.restype = ct.c_char_p
    for k in ks:
        ds = sorted(d for j, d in seeds if j == k)
        if gp or sage:
            commands = [f"h=thueinit(x^4-{k},1);"]
            commands.extend(f'print("SOL ",{d}," ",thue(h,{d}))' for d in ds)
            proc = subprocess.run([gp, "-q", "-f"] if gp else [sage, "-gp", "-q", "-f"],
                                  input="\n".join(commands + ["quit"]) + "\n",
                                  text=True, capture_output=True, timeout=65)
            if proc.stderr.strip():
                print("GP_STDERR", proc.stderr.strip())
            rows = {}
            for line in proc.stdout.splitlines():
                if line.startswith("SOL "):
                    _, d, pairs = line.split(maxsplit=2)
                    rows[int(d)] = ast.literal_eval(pairs)
            for d, pairs in rows.items():
                inspect(k, d, pairs)
            print("UNSOLVED", k, sorted(set(ds) - rows.keys()), flush=True)
        elif cypari:
            h = pari.thueinit(pari(f"x^4-{k}"), 1)
            for d in ds:
                inspect(k, d, pari.thue(h, d))
        else:
            pari.gp_read_str(f"h=thueinit(x^4-{k},1)".encode())
            for d in ds:
                v = pari.gp_read_str(f"thue(h,{d})".encode())
                inspect(k, d, ast.literal_eval(pari.GENtostr(v).decode()))
else:
    print("No PARI backend detected; seed enumeration alone does not close any equation.")
```
