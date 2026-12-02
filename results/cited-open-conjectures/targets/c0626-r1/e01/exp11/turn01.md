```python
from itertools import product
from functools import lru_cache

# Coordinates of the four tags are (0,0), (1,0), (0,1), (1,1).
R = [(r, sum(r)) for r in product(range(4), repeat=4)
     if (r[1]+r[3]) % 4 == 0 and (r[2]+r[3]) % 2 == 0]

@lru_cache(None)
def profiles(M):
    # Moving all same-tag blocks of four onto one already occupied
    # block-bearing tag only removes attainable sizes: for fixed residues
    # the upper endpoint is M - sum((m_i-r_i) % 4), which is unchanged.
    masks = {}
    for h in range(4):
        for small in product(range(4), repeat=3):
            main = M - sum(small)
            if main < 0:
                continue
            m = small[:h] + (main,) + small[h:]
            bits = 0
            for r, start in R:
                a,b,c,d = (x-y for x,y in zip(m,r))
                if min(a,b,c,d) >= 0:
                    blocks = a//4 + b//4 + c//4 + d//4
                    bits |= (((1 << (4*blocks+4))-1)//15) << start
            masks[bits] = m
    minimal = []
    for bits in sorted(masks, key=int.bit_count):
        if not any(bits & old == old for old, _ in minimal):
            minimal.append((bits, masks[bits]))
    return minimal

def search(q):
    n = 5*q
    weights = (5,-1,-2)  # x_0, any of x_1,...,x_4, x_5 modulo q
    caps = [[sum(1 << t for t in range(n+1) if w*t % q <= d)
             for d in range(q)] for w in weights]
    spare = []
    for t in range(n+1):
        need = n-t-(5*t % q)-4*((-t) % q)-((-2*t) % q)
        assert need % q == 0
        spare.append(need//q)
    K = [sum(1 << t for t,j in enumerate(spare) if 0 <= j <= C)
         for C in range(5)]
    tested = [0]*5
    for C in range(5):
        # C=sum floor(b_i/q). C>=5 immediately gives five whole q-blocks.
        # Concentrating C on a single originally block-bearing coordinate
        # only removes choices: the total available carries stays
        # C - #{i : (w_i*t mod q) > b_i mod q}, unless a cap fails.
        for V in range(q+7):
            # V=sum(q-1-b_i mod q). For V>=q+7, M>=(5-C)q+12,
            # and deleting at most three copies of each tag gives enough
            # same-tag blocks of four to select exactly (5-C)q tagged terms.
            M = (4-C)*q+5+V
            hard = [(bits,m) for bits,m in profiles(M)
                    if not (bits >> ((5-C)*q)) & 1]
            if not hard:
                continue
            for a in range(min(q-1,V)+1):
                for d in range(min(q-1,V-a)+1):
                    E = V-a-d
                    ca, cd = caps[0][q-1-a], caps[2][q-1-d]
                    for L in ((-1,) if C == 0 else (0,1,5)):
                        # Among equivalent small basis coordinates, only
                        # the minimum cap matters. Concentrate their total
                        # deficit to make that minimum as small as possible.
                        for v in (range(min(q-1,E)+1) if L == 1 else (0,)):
                            p = 3 if L == 1 else 4
                            e = E-v
                            if e > p*(q-1):
                                continue
                            ce = caps[1][max(0,q-1-e)]
                            if L == -1:
                                T = ca & cd & ce & K[0]
                            else:
                                big = ca if L == 0 else cd if L == 5 else caps[1][q-1-v]
                                small = ce
                                if L != 0: small &= ca
                                if L != 5: small &= cd
                                T = small & (K[C-1] | (K[C] & big))
                            tested[C] += 1
                            for bits,m in hard:
                                if not T & bits:
                                    ds = []
                                    for _ in range(p):
                                        z = min(q-1,e)
                                        ds.append(z)
                                        e -= z
                                    deficit = [a]+([v] if L == 1 else [])+ds+[d]
                                    b = [q-1-x+(C*q if i == L else 0)
                                         for i,x in enumerate(deficit)]
                                    assert sum(b)+sum(m) == 10*q-1
                                    print("CANDIDATE", q, "b", b, "m", m,
                                          "base t", [t for t in range(n+1) if T>>t&1],
                                          "tag t", [t for t in range(M+1) if bits>>t&1],
                                          flush=True)
                                    return True
    print("q", q, "exhausted; nontrivial compressed base tests by C:", tested, flush=True)
    return False

for q in (8,16,32,64):
    if search(q):
        break
```
