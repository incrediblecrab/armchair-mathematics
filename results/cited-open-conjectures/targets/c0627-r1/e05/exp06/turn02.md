```python
from math import comb

A = ((0,0,0), (0,1,1), (1,0,1), (1,1,0), (1,1,1))
stride = 1 << 24
digits = 0x777777
keep = (127 << 24) | digits

def indexed_counts(mask, F):
    cells = []
    for i, a in enumerate(A):
        for j, b in enumerate(A):
            if mask & (1 << (5*i+j)):
                g = (tuple(1-v for v in a) if F & (1 << j) else a) + b
                step = stride + sum(v << (4*h) for h, v in enumerate(g))
                cells.append([(x*step, comb(7, x)) for x in range(8)])
    assert len(cells) == 14

    # Seven cells on each side. Each key stores exact length and six residues
    # in separate nibbles; the fourth bit prevents carries between residues.
    def half(block):
        d = {0: 1}
        for choices in block:
            e = {}
            for key, w in d.items():
                for delta, mult in choices:
                    k = (key + delta) & keep
                    e[k] = e.get(k, 0) + w*mult
            d = e
        assert sum(d.values()) == 2**49
        return d

    left = half(cells[:7])
    right = half(cells[7:])
    counts = [0, 0]
    for key, w in right.items():
        n = key >> 24
        opposite = (0x888888 - (key & digits)) & digits
        for t, target in enumerate((8, 56)):
            if 0 <= target-n <= 49:
                counts[t] += w * left.get(((target-n) << 24) | opposite, 0)
    assert counts[0] == 0 and 0 < counts[1] <= comb(98, 56)
    print("support", mask, "Fmask", F, "N8", counts[0], "N56", counts[1],
          "half_states", (len(left), len(right)), flush=True)

for mask, F in ((31743, 18), (31743, 14), (31521729, 9)):
    indexed_counts(mask, F)
```
