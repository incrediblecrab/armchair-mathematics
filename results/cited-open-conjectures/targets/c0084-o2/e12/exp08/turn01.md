```python
from collections import Counter
from functools import lru_cache

# Coordinates are the simple-coroot pairings of g*rho, with rho=(1,1,1).
# The Cartan rows are (2,-1,-1), (-3,2,-3), (-1,-1,2).
E = (1, 1, 1)
def s(i, v):
    A, B, C = v
    if i == 0: return (-A, B + 3*A, C + A)
    if i == 1: return (A + B, -B, C + B)
    return (A + C, B + 3*C, -C)

def elt(word):
    v = E
    for ch in reversed(word):
        v = s("abc".index(ch), v)
    return v

def red(v):
    out = ""
    while v != E:
        i = next(i for i in range(3) if v[i] < 0)
        out += "abc"[i]
        v = s(i, v)
    return out

def ideal(word):
    I = {E}
    for ch in reversed(word):
        i = "abc".index(ch)
        I |= {s(i, v) for v in I}
    return I

def neighbors(I, v):
    out = set()
    for u in I:
        word = red(u)
        down = {elt(word[:i] + word[i+1:]) for i in range(len(word))}
        assert len(down) == len(word) and down <= I
        if u == v: out.update(down)
        if v in down: out.add(u)
    return out

base, yw, zw = "bacbacbacbcb", "bcbcbc", "abcbcbc"
y, z = elt(yw), elt(zw)
p, r = "a", "bcb"
# Both root rays are extreme in P's positive cone: the coefficients of
# u*alpha_a+v*b(alpha_c) are (u,3v,v). Thus p,r are the intrinsic simples.
m = elt(yw)
while True:
    moves = [elt(h + red(m)) for h in (p, r)]
    lower = [v for v in moves if len(red(v)) < len(red(m))]
    if not lower: break
    m = lower[0]
mw = red(m)
def level(n):
    if n == 0: return (m,)
    return tuple(elt("".join((p,r)[(start+j)%2] for j in range(n)) + mw)
                 for start in range(2))

I = ideal(base)
levels = [level(i) for i in range(5)]
for i, vs in enumerate(levels):
    print("intrinsic level", i, [(red(v), v in I) for v in vs])
assert all(v in I for vs in levels[:4] for v in vs)
assert all(v not in I for v in levels[4])
slice7 = set().union(*levels[:4])
assert len(slice7) == 7 and y in levels[1] and z in levels[2]
ny, nz = neighbors(I, y), neighbors(I, z)
print("control |I|, full degrees, slice degrees:",
      len(I), (len(ny), len(nz)), (len(ny & slice7), len(nz & slice7)))
assert (len(ny), len(nz), len(ny & slice7), len(nz & slice7)) == (20,17,3,4)
forced = set.union(*(ideal(red(v)) for v in levels[3]))
print("neighbors already forced by the two maxima:", len(ny & forced), len(nz & forced))

# A DFA reads a reduced top word left-to-right. Greedy left descent
# stripping recognizes Bruhat containment separately for each target.
targets = levels[3] + levels[4] + (elt(base),)
@lru_cache(None)
def advance(state, i):
    return tuple(s(i,v) if v[i] < 0 else v for v in state)

pinned, ext = Counter(), Counter()
def visit(A, B, C, state, n):
    if state[2] == E or state[3] == E: return
    if state[0] == E and state[1] == E:
        pinned[n] += 1
        if state[4] == E: ext[n] += 1
    if n == 24: return
    # (A,B,C)=w^{-1}rho. Use only ascents whose appended letter is
    # the child's first right descent; this gives each group element once.
    if A > 0:
        visit(-A, B+3*A, C+A, advance(state,0), n+1)
    if B > 0 and A+B > 0:
        visit(A+B, -B, C+B, advance(state,1), n+1)
    if C > 0 and A+C > 0 and B+3*C > 0:
        visit(A+C, B+3*C, -C, advance(state,2), n+1)

visit(*E, targets, 0)
print("length : pinned tops, of which extensions of base")
for n in range(12,25):
    print(n, pinned[n], ext[n])
```
