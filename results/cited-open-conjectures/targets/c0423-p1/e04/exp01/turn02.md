```python
from collections import Counter
from itertools import product
from math import isqrt

# For 3||t, normalize each bad coordinate by sign to 2 mod 5.
# Its residue mod 15 is then 2 or 7. A half-turn succeeds iff both occur.
B = 10_000_000
R = isqrt(20*B + 2)
mask = (1 << (B+1)) - 1

def offsets(residue, square_base):
    return [(v*v - square_base)//20
            for v in range(-R + (residue + R) % 30, R+1, 30)]

# Put the two odd coordinates first. In each list, index 0 means 2 mod 15.
odd = [offsets(17, 9), offsets(7, 9)]
even = [offsets(2, 4), offsets(22, 4)]
# n = 1 + odd_offset_1 + odd_offset_2 + even_offset.
def add_choices(bits, shifts):
    out = 0
    for h in shifts:
        out |= bits << h
    return out & mask

odd_bits = [sum(1 << h for h in shifts) for shifts in odd]
assert all(bits.bit_count() == len(shifts) for bits, shifts in zip(odd_bits, odd))
stuck = escape = 0
for i in range(2):
    for j in range(i, 2):
        pairs = add_choices(odd_bits[i] << 1, odd[j])
        for k in range(2):
            shells = add_choices(pairs, even[k])
            if i == j == k:
                stuck |= shells
            else:
                escape |= shells

def packed(bits):
    return bits.to_bytes((B+8)//8, "little")

stuck, escape = packed(stuck), packed(escape)
def has(bits, n):
    return (bits[n//8] >> (n%8)) & 1

# Cross-check the encoding against the actual half-turn on small shells.
axes = [(1, j, k) for j, k in product((1, -1), repeat=2)]
for n in range(2, 501, 3):
    t = 20*n + 2
    if t % 9 == 0:
        continue
    observed = set()
    for x in range(isqrt(t//3)+1):
        for y in range(x, isqrt((t-x*x)//2)+1):
            z = isqrt(t-x*x-y*y)
            if x*x+y*y+z*z != t or not all(v%5 for v in (x,y,z)):
                continue
            b = (x,y,z)
            ds = [(a, sum(u*v for u,v in zip(a,b))) for a in axes]
            (a,d), = [(a,d) for a,d in ds if d%3 == 0]
            image = tuple(2*(d//3)*u-v for u,v in zip(a,b))
            assert sum(v*v for v in image) == t
            observed.add("E" if any(v%5 == 0 for v in image) else "S")
    assert (has(stuck,n), has(escape,n)) == ("S" in observed, "E" in observed)

# t is squarefree iff 10n+1 is squarefree. Sieve those indices exactly.
limit = isqrt(10*B+1)
prime = bytearray(b"\1")*(limit+1)
for p in range(2, isqrt(limit)+1):
    if prime[p]:
        prime[p*p::p] = bytes((limit-p*p)//p+1)
sf = bytearray(b"\1")*(B+1)
for p in range(3, limit+1, 2):
    if p == 5 or not prime[p]:
        continue
    q = p*p
    start = (-pow(10, -1, q)) % q
    if start <= B:
        sf[start::q] = bytes((B-start)//q+1)

counts = Counter()
remaining = []
for n in range(2, B+1, 3):
    if not sf[n]:
        continue
    s, e = has(stuck,n), has(escape,n)
    counts["all",s,e] += 1
    if n > 1_000_000 and n%7 in (0,1,2,5):
        counts["beyond prior interval, unresolved mod 7",s,e] += 1
    if not e:
        remaining.append((n,s))

print("Counts: (population, has trapped bad triple, has escapable bad triple)")
for key, value in sorted(counts.items()):
    print(key, value)
print("Shells with no escapable bad triple:", len(remaining))
print("First 20 and last 5 (n, has trapped triple):", remaining[:20], remaining[-5:])

# A shell with no escapable bad triple need not be a counterexample:
# test it directly using Proposition 7.1, and verify any witness in P.
def direct(n):
    t = 20*n+2
    for w in range(isqrt(t)//5+1):
        r = t-25*w*w
        for u in range(1, isqrt(r)+1, 2):
            v = isqrt(r-u*u)
            if u*u+v*v != r:
                continue
            u1 = u if u%5 == 1 else -u
            v1 = v if v%5 == 1 else -v
            x, y, z = (u1-1)//10, (v1+5*w-1)//10, (v1-5*w-1)//10
            assert x*(5*x+1)+y*(5*y+1)//2+z*(5*z+1)//2 == n
            return (x,y,z)
    return None

misses, examples = [], []
for n,s in remaining:
    xyz = direct(n)
    if xyz is None:
        misses.append(n)
    elif len(examples) < 8 or n == remaining[-1][0]:
        examples.append((n,s,xyz))
print("Direct P witnesses for residual examples:", examples)
print("Certified nonrepresentations:", misses)
```
