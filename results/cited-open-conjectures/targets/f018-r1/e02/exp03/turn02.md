```python
from math import comb
from fractions import Fraction

def grid(n):
    return {1, n//4, n//2, 3*n//4, n-1}

def exhaustive(a, b, c, d, expected_sample):
    nx, ny, nz, nw = a+b, a+b+c+d, a+b+d, a+c
    total = 8**a * 5**b * 3**(c+d)
    # Pack the coefficient of z^Z w^W in byte slot Z*(nw+1)+W.
    # No digit can carry: every coefficient is bounded by total.
    width = (total.bit_length()+7)//8
    sw, sz = 8*width, 8*width*(nw+1)
    T = [[0]*(ny+1) for _ in range(nx+1)]
    T[0][0] = 1
    xmax = ymax = 0

    for arc, power in (("13", c), ("46", d), ("04", b), ("03", a)):
        for _ in range(power):
            for X in range(xmax, -1, -1):
                row = T[X]
                for Y in range(ymax, -1, -1):
                    v = row[Y]
                    if arc == "13":       # 1+y(1+w)
                        row[Y+1] += v + (v << sw)
                    elif arc == "46":     # 1+y(1+z)
                        row[Y+1] += v + (v << sz)
                    else:
                        upper = T[X+1]
                        upper[Y] += v
                        u = v if arc == "04" else v + (v << sw)
                        row[Y+1] += u
                        upper[Y+1] += u + (u << sz)
            xmax += arc in ("03", "04")
            ymax += 1

    best = least = None
    tests = sampled = failures = ties = checksum = 0
    gx, gy = grid(nx), grid(ny)
    for X, row in enumerate(T):
        for Y, packed in enumerate(row):
            raw = memoryview(packed.to_bytes(width*(nz+1)*(nw+1), "little"))
            H = [[int.from_bytes(raw[i:i+width], "little")
                  for i in range(base, base+(nw+1)*width, width)]
                 for base in range(0, len(raw), (nw+1)*width)]
            assert H[0][0] == comb(nx,X)*comb(ny,Y)
            checksum += sum(map(sum,H))
            count = 0
            for Z in range(1, nz):
                prev, cur, nxt = H[Z-1:Z+2]
                for W in range(1, nw):
                    L, M, R = prev[W+1], cur[W], nxt[W-1]
                    den = L*R
                    if not den:
                        continue
                    count += 1
                    num = M*M
                    delta = num-den
                    failures += delta < 0
                    ties += delta == 0
                    lowratio = best is None or num*best[1] < den*best[0]
                    lowdiff = least is None or delta < least[0]
                    if lowratio or lowdiff:
                        center = (Z-a-b, a+b+c-X-Y, Z+W-ny, b+d-Y)
                        rec = ((X,Y), (Z,W), center, (L,M,R))
                        if lowratio:
                            best = (num, den, rec)
                        if lowdiff:
                            least = (delta, rec)
            tests += count
            if X in gx and Y in gy:
                sampled += count
    assert sampled == expected_sample and checksum == total
    print("powers", (a,b,c,d), "all source pairs", (nx+1)*(ny+1),
          "LR>0", tests, "negative", failures, "equal", ties)
    print("min ratio", Fraction(*best[:2]), best[2])
    print("min difference", *least, flush=True)

for m, sampled in ((4,(1439,1505)), (8,(6169,6560)), (12,(14185,15153))):
    for (c,d), count in zip(((m+1,2*m-1), (2*m-1,m+1)), sampled):
        exhaustive(m,2*m,c,d,count)
```
