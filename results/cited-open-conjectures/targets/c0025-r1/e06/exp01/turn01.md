```python
from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import lcm, prod
import shutil
import subprocess
import numpy as np
from sympy import Matrix, eye

G = 2**24 * prod(2**d - 1 for d in (2, 6, 8, 12))
H = 6 * 2**12 * (2**4 - 1) * prod(2**d - 1 for d in (2, 4, 6))
print("|G|, |H|, degree:", G, H, G // H)
assert G % H == 0 and H % 7 == 0 and H % 49 != 0 and H % 13 and H % 17

if shutil.which("gap"):
    gap_code = r'''
    if LoadPackage("ctbllib") <> fail then
      g := CharacterTable("F4(2)");; h := CharacterTable("O8+(2).S3");;
      if g <> fail and h <> fail then
        go := OrdersClassRepresentatives(g);; ho := Set(OrdersClassRepresentatives(h));;
        cs := SizesCentralizers(g);;
        miss := Filtered([1..Length(go)], i -> not go[i] in ho);;
        Print("H orders: ",ho,"\nAbsent-order classes (order,centralizer): ",
              List(miss,i->[go[i],cs[i]]),"\nOrder-sieve mass: ",
              Sum(miss,i->1/cs[i]),"\n");
        f := GetFusionMap(h,g);;
        if f <> fail then
          outside := Difference([1..Length(go)],Set(f));;
          Print("Stored full-normalizer fusion; missed classes: ",
                List(outside,i->[go[i],cs[i]]),"\nDelta: ",
                Sum(outside,i->1/cs[i]),"\n");
        fi;
      fi;
    fi;
    QUIT;
    '''
    try:
        r = subprocess.run(["gap", "-q", "-b"], input=gap_code, text=True,
                           capture_output=True, timeout=40)
        print((r.stdout + r.stderr).strip())
    except subprocess.TimeoutExpired:
        print("Local GAP timed out; using the fusion-independent certificate.")

# Independent certificate: enumerate Frobenius-stable Weyl orbits of
# prime-order torus points. Store the columns of each Weyl matrix doubled.
def reflect(x, i):
    a, b, c, d = x
    if i == 0:
        return (a, c, b, d)
    if i == 1:
        return (a, b, d, c)
    if i == 2:
        return (a, b, c, -d)
    k, rem = divmod(a-b-c-d, 2)
    assert rem == 0
    return (a-k, b+k, c+k, d+k)

identity = tuple(tuple(2*int(i == j) for i in range(4)) for j in range(4))
weyl = {identity}
todo = [identity]
while todo:
    m = todo.pop()
    for i in range(4):
        n = tuple(reflect(x, i) for x in m)
        if n not in weyl:
            weyl.add(n)
            todo.append(n)
assert len(weyl) == 1152
W = np.array(sorted(weyl), dtype=np.int64).transpose(0, 2, 1)

# Doubled roots in the same coordinates.
short = [tuple(2*s*int(i == j) for i in range(4))
         for j in range(4) for s in (-1, 1)] + list(product((-1, 1), repeat=4))
long = [tuple(2*(s*int(i == j) + t*int(i == k)) for i in range(4))
        for j, k in combinations(range(4), 2) for s, t in product((-1, 1), repeat=2)]
roots = np.array(short + long)
prime_mass = Q(0)
missed_7_type = []
for p in (13, 17, 7):
    seen = {(0, 0, 0, 0)}
    for v in product(range(p), repeat=4):
        if v in seen:
            continue
        x = np.array(v)
        images = ((W @ x) * pow(2, -1, p)) % p
        orbit = set(map(tuple, images.tolist()))
        seen.update(orbit)
        transport = W[np.all(images == (2*x) % p, axis=1)]
        if not len(transport):
            continue
        vanishes = (roots @ x) % p == 0
        ns, nl = int(sum(vanishes[:24])), int(sum(vanishes[24:]))
        if p == 7 and (ns, nl) not in ((0, 6), (6, 0)):
            continue
        fixed_roots = roots[vanishes].T
        w = next(m for m in transport if np.array_equal(m @ fixed_roots, 2*fixed_roots))
        tor = abs(int((2*eye(4) - Matrix(w.tolist())/2).det()))
        print("p, torus representative, vanishing (short,long), |T|:",
              p, v, (ns, nl), tor)
        if p in (13, 17):
            assert ns == nl == 0
            prime_mass += Q(1, tor)
        elif (ns, nl) == (0, 6):
            # The long-root A2 Singer subgroup in H has SHORT centralizing
            # roots. All order-7 subgroups of H are Sylow and H-conjugate.
            missed_7_type.append((v, tor))
        else:
            assert (1, 2, 4, 0) in orbit
    assert len(seen) == p**4

assert len(missed_7_type) == 1 and missed_7_type[0][1] == 7

# Enumerate the split A2(2) centralizer factor, including its mixed-order
# contributions. An invertible binary map is specified by its three columns.
hist = Counter()
for a, b, c in product(range(1, 8), repeat=3):
    f = (0, a, b, a^b, c, a^c, b^c, a^b^c)
    if len(set(f)) != 8:
        continue
    walked = set()
    order = 1
    for i in range(8):
        if i not in walked:
            j, k = i, 0
            while j not in walked:
                walked.add(j)
                j, k = f[j], k+1
            order = lcm(order, k)
    hist[order] += 1

C = missed_7_type[0][1] * sum(hist.values())
mixed = {7*d: Q(count, C) for d, count in sorted(hist.items()) if d % 7}
short_bound = prime_mass + mixed[21] + mixed[28]
bound = prime_mass + sum(mixed.values())
print("Order-13 and order-17 mass:", prime_mass)
print("Missed 7-part representative and |C_G(s)|:", missed_7_type[0][0], C)
print("GL3(2) order histogram:", sorted(hist.items()))
print("Missed 7-part mass by element order:", {k: str(v) for k, v in mixed.items()})
print("Using just orders 13,17 and missed types at 21,28:", short_bound,
      "excess:", short_bound-Q(89,325))
print("Using the whole missed 7-part fiber:", bound, "excess:", bound-Q(89,325),
      "certified derangements:", G*bound)
assert short_bound > Q(89,325)
```
