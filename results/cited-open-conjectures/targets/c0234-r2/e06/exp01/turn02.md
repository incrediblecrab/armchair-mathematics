```python
# Independent exhaustive check of primitive blocks (both ends nonunit).
# Strip unit ends by cyclicity of trace. For a primitive width b>=2,
# v and v* have leading terms (1+c_b)t^(b-2) and (1+c_1)t^(b-2)
# at infinity. Thus deg_infinity(vv*)=2b-4, forcing b=d+1.
# At that width the two unpadded/once-padded traces must be
# z^b and z^(b+1)+z^(b-1). This check does not use norm factorizations.
S = 32
mask = (1 << S) - 1
def scale(p, c):
    if c == 1:
        return p
    a, h = p & mask, p >> S
    wp = h | ((a ^ h) << S)
    return wp if c == 2 else p ^ wp

def primitive(d):
    b = d+1
    goal0, goal1 = 1 << b, (1 << (b+1)) ^ (1 << (b-1))
    first_pass = 0
    hits = []
    def visit(j, A, B, C, D, total, word):
        nonlocal first_pass
        U, W = (A << 1) ^ B, (C << 1) ^ D
        if j == b-1:
            # The z^(b-2) coefficient of the unpadded trace is sum(c_i).
            c = total
            if c in (2,3) and U ^ scale(C,c) == goal0:
                first_pass += 1
                if (U << 1) ^ scale(A,c) ^ W == goal1:
                    x = (word << 2) | c
                    hits.append(''.join(str((x >> (2*i)) & 3)
                                        for i in reversed(range(b))))
            return
        for c in (1,2,3):
            visit(j+1,U,scale(A,c),W,scale(C,c),total^c,(word<<2)|c)
    # First endpoint fixed to omega by field Frobenius, which swaps 2 and 3.
    visit(1,2,1 << S,1,0,2,2)
    flip = str.maketrans('23','32')
    return 2*first_pass, sorted(hits + [w.translate(flip) for w in hits])

for d in (4,6,8,10,12,14):
    passed, hits = primitive(d)
    print("d", d, "primitive width", d+1, "unpadded trace alone", passed,
          "both traces", len(hits), "words", hits, flush=True)
```
