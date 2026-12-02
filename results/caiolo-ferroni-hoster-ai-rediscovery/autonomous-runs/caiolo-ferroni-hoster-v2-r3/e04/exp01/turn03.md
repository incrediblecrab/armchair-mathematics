```python
from fractions import Fraction
from itertools import permutations
from math import comb

def spike(r):
    v = (1 << r) - 1
    vectors = [1 << i for i in range(r)] + [v ^ (1 << i) for i in range(r)] + [v]
    n = len(vectors)
    old_rank = bytearray(1 << n)
    for S in range(1, 1 << n):
        piv = [0] * r
        bits = S
        while bits:
            bit = bits & -bits
            bits ^= bit
            a = vectors[bit.bit_length()-1]
            while a:
                i = a.bit_length()-1
                if piv[i]:
                    a ^= piv[i]
                else:
                    piv[i] = a
                    old_rank[S] += 1
                    break
    odds = [(v ^ s) | (s << r) for s in range(v+1) if s.bit_count() & 1]
    C = odds[0]
    assert all(old_rank[S] == r-1 for S in odds)
    return n, C, odds[1:], old_rank, bytes(old_rank[S | C] for S in range(1 << n))

def rank_array(r, data, m, relax):
    n, C, others, old, joint = data
    blocks = []
    for j in range(m+1):
        block = bytearray(min(a+j,b) for a,b in zip(old,joint))
        if relax:
            S = C
            while True:
                if S.bit_count()+j >= r:
                    assert block[S] == r-1
                    block[S] = r
                if not S:
                    break
                S = (S-1) & C
        blocks.append(block)
    return bytearray().join(blocks[J.bit_count()] for J in range(1 << m))

def flag_gamma(r, rk):
    # Enumerate actual labeled flats. No spike flat types or incidence-inverse code.
    top = len(rk)-1
    alpha = [1] + [0]*((1 << (r-1))-1)
    chains = {}
    for F in range(1,top):
        k = rk[F]
        if k == r:
            continue
        outside = top ^ F
        while outside:
            bit = outside & -outside
            if rk[F | bit] == k:
                break
            outside ^= bit
        else:
            q = 1 << (k-1)
            cur = [1] + [0]*(q-1)
            S = (F-1) & F
            while S:
                child = chains.get(S)
                if child is not None:
                    offset = len(child)
                    for i,a in enumerate(child):
                        cur[offset+i] += a
                S = (S-1) & F
            chains[F] = cur
            for i,a in enumerate(cur):
                alpha[q+i] += a
    beta = alpha[:]
    for i in range(r-1):
        bit = 1 << i
        for S in range(len(beta)):
            if S & bit:
                beta[S] -= beta[S ^ bit]
    assert min(beta) >= 0
    full = len(beta)-1
    g = [0]*((r-1)//2+1)
    for S in range(1 << (r-2)):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[full ^ S]
    return tuple(g), len(chains)+2

def euler_gamma(r):
    g = [0]*((r-1)//2+1)
    for w in permutations(range(r)):
        asc = sum(1 << i for i in range(r-1) if w[i] < w[i+1])
        if asc < (1 << (r-2)) and not (asc & (asc << 1)):
            g[asc.bit_count()] += 1
    return tuple(g)

def add(g,e,h):
    return tuple(a+h*b for a,b in zip(g,e))

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [tuple(y-x for x,y in zip(a,b)) for a,b in zip(values,values[1:])]
    return out

def signed_num(g,t):
    a,b = t.as_integer_ratio()
    return sum(c*a**i*b**(len(g)-1-i) for i,c in enumerate(g))

checks = 0
for r in range(3,8):
    data = spike(r)
    others = data[2]
    L = len(others)
    e = euler_gamma(r)
    grid = tuple(range(r+1)) if r < 7 else (0,1,4)
    bases = [[],[]]
    for m in grid:
        for relax in (0,1):
            ranks = rank_array(r,data,m,relax)
            base,nflats = flag_gamma(r,ranks)
            checks += 1
            bases[relax].append(base)
            prev = 0
            for h in sorted({1,L//2,L}):
                for S in others[prev:h]:
                    assert ranks[S] == r-1
                    ranks[S] += 1
                prev = h
                g,nf = flag_gamma(r,ranks)
                checks += 1
                assert g == add(base,e,h), (r,m,relax,h,base,g,e)
                assert nf == nflats + (r-1)*h
            if r == 7 and m == 4:
                print("Independent labeled flags: r,m,relax =",r,m,relax,
                      "flats and gamma at h=0:",nflats,base,
                      "at h=L:",nf,g,flush=True)
    assert bases[1][0] == add(bases[0][0],e,1)
    if r == 7:
        assert bases[0][0] == (384,20612,75611,17136)
        assert bases[0][-1] == (7427,453423,1911824,523640)
        assert bases[1][-1] == (7637,470644,1997421,550226)
        continue

    # The grouped-flat formula bounds the binomial-basis degree by r-1.
    # Recover its columns independently from labeled flags; test the spare sample m=r.
    objs = []
    for line in bases:
        cols = differences(line)
        assert not any(cols.pop())
        objs += [cols[0],add(cols[0],e,L)] + [g for g in cols[1:] if any(g)]
    assert all(g[0]>0 and g[-1]>0 for g in objs)
    cuts = []
    d = (r-1)//2
    for exp in range(-20,21):
        if len(cuts) == d-1:
            break
        t = -Fraction(2)**exp
        if all((-1)**(1+len(cuts))*signed_num(g,t)>0 for g in objs):
            cuts.append(t)
    assert len(cuts) == d-1
    print("r",r,"all m>=0, both modes, h=0..",L,
          "cuts",[str(t) for t in cuts],"minimum endpoints",
          min(g[0] for g in objs), min(g[-1] for g in objs),flush=True)
print("Independent labeled flat-flag polynomials computed:",checks)
```
