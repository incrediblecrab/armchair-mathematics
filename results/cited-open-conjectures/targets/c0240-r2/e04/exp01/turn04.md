```python
import base64, struct, time, zlib
from collections import Counter
import numpy as np

encoded = """c-l49zi(Vc5C`y!&yI7y<AmVn2LBDnjVrEBMU~n$iXs;g7;wnuzo4LijtX5D7ZzDMs>BtsB6EJ0B6L8o7l@PPvbXzX-^_Qrk7j4~-rJow*L{Sg*0olv)om?Cttz8;Ic`a$x3;yl)I|ENv?)vd)ej!X(%=%BGx%_8tKBROzr#o(!xqMpJbJnPtldOLw@)4~H<9b+Y%Dp~AHhh@+V9wu$l50-k5`(=4V)Q?-1rHQoSXOW@2xhGn|I=*+eF?w1Fi@Trx#b7rCSL*Qg!PNtmM3p91;8tw6`0~>V4T~9R@80W>*9$fWW-1ON&6vlj7IBkKoUOe+qzuWr1^UMI-k>{7n3T62YcC^ZE-w@eD>E%+?cysSo(5r-zJ~nPOfi#nBAR!Q`5jo7B<BT_{YnT`omAmi1qNZgU#zpThQJ=`)}&_yK01<>wQ{Jy^wgbcz$76jL9Df_O0<HK-8uQYv^XX~dbfqPB#s3F8R7EtpFqRZsG%3Z^{X>Qw<8mbs5zVbw*!8^uGObM<3}>~m5uD@!o;DyvQl&I?{EQqtS0zT!1ihZ(ZZaftvQtrB+?De6^LF%kQ`-0Gm<C_@hl-<0z2SspCQBM}m@2Vzo?e9h!Qgh=>A?1K0<Lw+<l$0|?wNbG<}wP%haf+u_+>O_p;b>~<ICOg7=!Ue*nz{fC=$#v9-cZ@hs*vKW5;_9|6xx`=hgbjp=gxdjgb_u&jn0*2dO5_N<i|1wOMZs^xe}MjaZjw&vjZW!}PU#KBaRKn8%Uhmy8F{6V6wzgqKqLEL<fs7ny2s1a?=)X7;S;gTPdHyLkzCCxPlQk+&M90Z#vqaj+}RNciyn_R_VfxOQM<$?Pnb}!2L--_CgUY>i4wuXK3g4qZJVg`CwDj_6HcW3$~uwqD-*k%QTa`EH02kxgG#%X5u0>aRffZ=!WU5d1!(fW1;EEc?qh~*emi8V7x<b>#u1n+BHpna3q}5$7|PDiVMok)s#v6YBuk6v2p1Lae3YCG%YUm4lZTZ6c@Qb`Y*FMXp~w?Jkw0oh{&E#YKbeiU?B0!eLEf;#4fVeum)AX31tK?q;38j~;7!Ko`s?Vk$_@ml`7j0N1+NS8<R5ZpN93au<ngXJ&Ict(u~x)XkPk|c4@wZc;(zI)u`v"""
cases = list(struct.iter_unpack("<BII", zlib.decompress(base64.b85decode(encoded))))
assert len(cases) == 248 and cases == sorted(cases)
n, U = 29, (1 << 29) - 1
pc = np.array([i.bit_count() for i in range(32768)], dtype=np.uint8)

def rot(x, t):
    return ((x << t) & U) | (x >> (29-t))

def subs(mask):
    s = mask
    while s:
        yield s
        s = (s-1) & mask

assert set(subs(21)) == {1, 4, 5, 16, 17, 20, 21}

def positions(s):
    while s:
        bit = s & -s
        yield bit.bit_length()-1
        s ^= bit

def ands(values):
    a = np.full(1 << len(values), U, dtype=np.uint32)
    for i, v in enumerate(values):
        h = 1 << i
        a[h:2*h] = a[:h] & v
    return a

def small_weights(m, maxr):
    pts = list(positions(m))
    vals = [sum(1 << ((i-j) % 29) for j in pts) for i in pts]
    a, b = ands(vals[:len(vals)//2]), ands(vals[len(vals)//2:])
    stride = max(1, (1 << 20)//len(b))
    counts = Counter()
    for i in range(0, len(a), stride):
        z = (a[i:i+stride, None] & b).ravel()
        z = z[pc[z & 32767] + pc[z >> 15] <= maxr]
        k, v = np.unique(z, return_counts=True)
        counts.update(dict(zip(k.tolist(), v.tolist())))
    assert all(q & 1 for q in counts)
    return counts

def scan(c, m, ranks, crosscheck):
    assert m.bit_count() == c
    maxr = ranks.bit_length()-1
    w = small_weights(m, maxr)
    levels = [[] for _ in range(maxr+1)]
    for q, v in w.items():
        levels[q.bit_count()].append((q, v))
    wins = [rot(m, t) for t in range(29)]
    if crosscheck:
        exact = {}
        for t, D in enumerate(wins):
            for h in subs(D):
                exact[h] = exact.get(h, 0) | (1 << t)
        exact[0] = U
        direct = Counter(exact.values())
        assert w == {q:v for q,v in direct.items() if q & 1 and q.bit_count() <= maxr}

    excluded, summary, examples = Counter(), {}, []
    for r in range(1, maxr+1):
        if ranks >> r & 1:
            cache = {}
            def eligible(q):
                s = q // (q & -q)
                if s not in cache:
                    J = U
                    for t in positions(s):
                        J &= wins[t]
                    cache[s] = (1 << J.bit_count()) - excluded[s]
                    assert cache[s] >= 0
                return cache[s]
            tested = alive = mx = 0
            for q, v in levels[r]:
                if any(rot(q, 29-i) < q for i in positions(q ^ 1)):
                    continue
                ub = sum((1 if s.bit_count() & 1 else -1)*eligible(s) for s in subs(q))
                assert v <= ub <= r*eligible(1)
                if crosscheck:
                    assert ub == sum(a for p,a in direct.items() if p & q and p.bit_count() >= r)
                tested += 1
                mx = max(mx, ub)
                if ub > 1 << c:
                    alive += 1
                    if len(examples) < 3:
                        examples.append((r, q, ub))
            assert r*tested == len(levels[r])
            summary[r] = tested, alive, mx
        if r < maxr:
            for q, v in levels[r]:
                excluded[1] += v
                for s in subs(q ^ 1):
                    excluded[s | 1] += v
    return summary, examples

start = time.monotonic()
remaining, idx = [], 0
while idx < len(cases):
    c = cases[idx][0]
    stats, maxima, example = Counter(), {}, None
    while idx < len(cases) and cases[idx][0] == c and time.monotonic()-start < 250:
        _, m, ranks = cases[idx]
        result, ex = scan(c, m, ranks, idx < 2)
        stats["classes"] += 1
        left = 0
        for r,(tested, alive, mx) in result.items():
            stats["anchors"] += tested
            stats["residual anchors"] += alive
            maxima[r] = max(maxima.get(r, 0), mx)
            if alive:
                left |= 1 << r
        if left:
            remaining.append((c, m, left))
            stats["residual classes"] += 1
            if example is None:
                example = m, ex
        idx += 1
    print(c, dict(stats), "max eligible weights:", maxima, "first residual:", example, flush=True)
    if time.monotonic()-start >= 250:
        break
print("processed prefix:", idx, "elapsed:", round(time.monotonic()-start,1), flush=True)
blob = b"".join(struct.pack("<BII", *row) for row in remaining)
print("remaining processed classes/ranks:", len(remaining), base64.b85encode(zlib.compress(blob,9)).decode())
```
