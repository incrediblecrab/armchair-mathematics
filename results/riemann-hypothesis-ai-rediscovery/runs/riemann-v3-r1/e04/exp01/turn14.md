```python
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import os
import re

# Replace the interval-valued minimizer by a single explicit dyadic polynomial.
# Each autocorrelation multiplies just one uncertain Toeplitz entry.
lo = [126066139, -37457128, 11999651, 11414127, 10796327, 10155171, 9497712]
hi = [126066141, -37457121, 11999687, 11414310, 10797122, 10158202, 9508179]
midq = [36393400, 1753900, -15205500, -21267800, -20125800, -13199000]

def gram_bounds(q):
    corr = [sum(x*x for x in q)] + [
        2*sum(q[j]*q[j+k] for j in range(len(q)-k))
        for k in range(1, len(q))]
    return tuple(sum(op(c*l, c*h) for c, l, h in zip(corr, lo, hi))
                 for op in (min, max))

for D in (16, 64, 256, 1024):
    near = [round(F(x*D, 10**8)) for x in midq]
    q = min(((D,) + c for c in product(*(range(v-1, v+2) for v in near))),
            key=lambda c: gram_bounds(c)[1])
    lb, ub = (F(x, 10**8*D**2)-1 for x in gram_bounds(q))
    print("Q numerator =", q, "denominator =", D,
          "squared error in", lb, ub, "strictly below 0.0532:", ub < F(532, 10000))
    # A single zero a would imply (1+ub)|a|² >= 1.
    radius = 974
    print("excludes |a| <=", F(radius, 1000),
          (1+ub)*F(radius, 1000)**2 < 1)

# Look only for the public Mathlib Fourier sources, to identify the precise
# pointwise/L² compatibility API rather than guessing declaration names.
roots = [Path("."), Path(".lake/packages/mathlib"), Path("mathlib"), Path("mathlib4")]
roots.extend(Path(p) for p in os.environ.get("LEAN_SRC_PATH", "").split(os.pathsep) if p)
dirs = {p.resolve() for r in roots for p in [r/"Mathlib/Analysis/Fourier"] if p.is_dir()}
if not dirs:
    print("Mathlib Fourier sources not present in the Python workspace")
for d in sorted(dirs):
    for p in sorted(d.rglob("*.lean")):
        text = p.read_text()
        if "fourierTransformₗᵢ" not in text and "Plancherel" not in text:
            continue
        print(p.name)
        for decl in re.finditer(r"(?m)^(?:protected |private |nonrec )*(?:theorem|lemma) "
                                r"([^\s(:{]+)", text):
            i = decl.start()
            stmt = text[i:i+500].split(":= by", 1)[0].split("\n\n", 1)[0]
            if any(w in stmt for w in ("Integrable", "MemLp", "=ᵐ", "norm_fourier",
                                       "fourierTransformₗᵢ")):
                print(stmt[:400])
```
