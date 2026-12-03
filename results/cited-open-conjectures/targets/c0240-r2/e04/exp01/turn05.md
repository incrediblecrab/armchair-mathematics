```python
import base64, random, struct, time, zlib
from collections import Counter
from functools import lru_cache

encoded = """c-l48Jx^3Y6b4`v`Pf}p{DQsvPpsr8SW#0OLa213DC57du&}f;+i5{$?5qrx5Q57!F@`9zqautj%)FkR^G^5V%$d1!&pr2Ce+Dx)JvKIW<Np4ei4ktT2Xf@rQtUTJxcvpVlCe1$PL432u$*(|mtdQfU;&IQ`~t>v<gi|!8bvxVdSC}Q%;$7c&;vWT4C5J}Wmm?Jg5L$sxd}~P1@VFS4q^|;7wg!%uMa)16Q7R$v@V&{(8vlDCfX*KVt$LxCqVH4ww0G20y7z}VP<vvabK|tt2mBMG4P?C5r>1h5i0OaD|lR0I5V!OEn#cII09z{=ed~G7OPPW3XTfkaE<5K3GNyeoGLb0sOnw8e!*b@jGg4JgM#CN6Gci|=jtg7UTq5U4R=cfxI0CxC{i?vn22={Zws~yfENX?xII{Ik3>jB4@AEp`I^ar2$ArKSOf7=kT0K{<1SD5NGyX$wP%haf+u_+>O?HU>&dYWOm>9#gbRdCL^6@db=2+NG2%R7BbQ7foJ)MVCu|^0B-}EXvqsn+Vb%#eDUt0G*(um7_(uE#^y$(hjnW&9(i@G^8;acmV5`YpgC-+K8c7jNHVLr~V!Hr%-r~pA-%~y=;S;gOKUY33kzCDPo(Q2toKv_+EP_ZT@MK3MT((%=*kXBOD__2LiA$a^p`Zr^9z&Dym65+F5p2w`)pgoPs}nuWAL(!+L>)x(%ETH+lf0=;BzZw%nKMdyOlMSOd{W>M6hA@y5%50u+C0a!+5EQ6Rxj{1my9EDu86qcc3diCyeoEK=a}<RahYl&I>JT8g;#W~%(^=x7#UWh8+MU&>~tZsMIlon=fKyD$WN^i`EwOUf0^!?bZ?HF7s!DP9*Cw!q-``JouH5g$Qbg&bx#GFEFX@$>}<vXi`hLE<j6^ZO#U`cc5RJF>2gHIyGC}UP#G!Kb9pIBp>iZjp%hZ6j39*?<@^WrxOyJ"""
cases = list(struct.iter_unpack("<BII", zlib.decompress(base64.b85decode(encoded))))
assert len(cases) == 222 and cases == sorted(cases)
n, U = 29, (1 << 29) - 1

# A row-code coset is one color in the anchored weighted clique problem.
# If every nonzero codeword meets every B+t, then two different holes of
# this color cannot have a common witness. This bounds all anchors at once.
def find_certificate(m, restarts, quota, seed):
    B = [i for i in range(n) if not (m >> i & 1)]
    b = len(B)
    N = 1 << b
    full = (1 << N) - 1
    half = [full // ((1 << (1 << j)) + 1) for j in range(b)]
    inc = [[(i-x) % n for x in B] for i in range(n)]
    rng = random.Random((m << 10) + seed)

    @lru_cache(maxsize=16384)
    def extend(span, v):
        # Indices of the set bits of span are vectors of F_2^b.
        other, z = span, v
        while z:
            k = z & -z
            low = half[k.bit_length()-1]
            other = ((other & low) << k) | ((other >> k) & low)
            z ^= k
        return span | other

    initial = [1] * n
    cols = [0] * n
    for j, i in enumerate(B):
        cols[i] = 1 << j
        for t in inc[i]:
            initial[t] = extend(initial[t], cols[i])
    free = [i for i in range(n) if m >> i & 1]
    total = 0

    for restart in range(restarts):
        rng.shuffle(free)
        nodes = 0

        def search(todo, spans):
            nonlocal nodes
            nodes += 1
            if not todo:
                return cols.copy()
            size = N+1
            for i in todo:
                forbidden = 0
                for t in inc[i]:
                    forbidden |= spans[t]
                dom = full ^ forbidden
                k = dom.bit_count()
                if not k:
                    return None
                if k < size:
                    size, best, choices = k, i, dom
            rest = [i for i in todo if i != best]
            for _ in range(min(size, 8)):
                if nodes >= quota:
                    break
                pivot = rng.randrange(N)
                tail = choices >> pivot
                v = (pivot + (tail & -tail).bit_length()-1 if tail
                     else (choices & -choices).bit_length()-1)
                choices ^= 1 << v
                cols[best] = v
                new = spans.copy()
                for t in inc[best]:
                    new[t] = extend(spans[t], v)
                result = search(rest, new)
                if result is not None:
                    return result
            return None

        sol = search(free, initial)
        total += nodes
        if sol is not None:
            return sol, total
    return None, total

def verify(m, cols):
    B = [i for i in range(n) if not (m >> i & 1)]
    b = len(B)
    assert len(cols) == n and all(0 < v < (1 << b) for v in cols)
    windows = [sum(1 << ((i+t) % n) for i in B) for t in range(n)]
    rows = [sum(((v >> j) & 1) << i for i,v in enumerate(cols)) for j in range(b)]
    code = [0]
    for row in rows:
        code.extend([row ^ x for x in code])
    assert len(set(code)) == (1 << b)
    assert all(all(x & w for w in windows) for x in code[1:])
    assert (1 << n) // len(code) == (1 << m.bit_count())

start = time.monotonic()
stats, hardest, remaining = Counter(), {}, []
nodes_total = 0
for c,m,ranks in cases:
    assert m.bit_count() == c
    if time.monotonic() - start > 240:
        remaining.append((c,m,ranks))
        continue
    cols, nodes = find_certificate(m, 24, 120, 0)
    nodes_total += nodes
    if cols is None:
        remaining.append((c,m,ranks))
        continue
    verify(m, cols)
    stats[c] += 1
    if c not in hardest or nodes > hardest[c][0]:
        hardest[c] = (nodes, m, cols)

print("classes with verified clique upper bound 2^c:", sorted(stats.items()))
print("hardest verified case at each c: c, nodes, C mask, columns at positions 0..28")
for c, record in sorted(hardest.items()):
    print(c, *record)
print("remaining classes (c,C mask,minimum-rank bitset):", remaining)
print("total search nodes:", nodes_total, "elapsed seconds:", round(time.monotonic()-start,1))
```
