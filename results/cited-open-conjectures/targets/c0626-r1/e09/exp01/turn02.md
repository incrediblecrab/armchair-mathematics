```python
from itertools import combinations
from functools import cache
from collections import Counter

P = range(9)
add = [[3*((i//3+j//3)%3)+(i%3+j%3)%3 for j in P] for i in P]
neg = [3*((-(i//3))%3)+(-(i%3))%3 for i in P]
triples = [(i,i,i) for i in P] + [
    t for t in combinations(P,3) if add[add[t[0]][t[1]]][t[2]] == 0]
ALL = 511

@cache
def pack(r):
    # k=(sum(r)-2)/3 blocks. Bit 9 means pairs alone suffice;
    # low nine bits allow one XOR-zero quadruple of that spatial sum.
    R = sum(r)
    if R == 2:
        return 1023
    mask = 0
    for i,j,k in triples:
        if (r[i] >= 3 if i == k else r[i] and r[j] and r[k]):
            s = list(r)
            for x in (i,j,k):
                s[x] -= 1
            mask |= pack(tuple(s))
            if mask == 1023:
                return mask
    if R in (5,8):
        seq = [i for i in P for _ in range(r[i])]
        total = 0
        for x in seq:
            total = add[total][x]
        if R == 5:
            for x in seq:
                mask |= (1<<neg[x]) | (1<<neg[add[total][neg[x]]])
        else:
            for x,y in combinations(seq,2):
                if add[x][y] == total:
                    mask |= (1<<neg[x]) | (1<<neg[y])
    return mask

# Restore one stripped triple at *each* heavy site before testing. Success
# persists under any further restorations, since those triples are blocks.
for text in ('210110000','220100000','221210000','122200100','211220000','220220000'):
    r = tuple(map(int,text))
    maxtr = (41-sum(r))//3
    bad = {0: ALL ^ (pack(r)&ALL)}
    assert bad[0]
    for sz in range(1,10):
        for sites in combinations(P,sz):
            b = sum(1<<i for i in sites)
            if any((b^(1<<i)) not in bad for i in sites):
                continue
            c = tuple(r[i]+3*((b>>i)&1) for i in P)
            holes = ALL ^ (pack(c)&ALL)
            if holes:
                bad[b] = holes
    print(text, "surviving nonempty heavy supports by (size,hole count):",
          sorted(Counter((b.bit_count(),h.bit_count()) for b,h in bad.items() if b).items()))
    maximal = [b for b in bad if b and all((b|(1<<i)) not in bad for i in P if not b>>i&1)]
    print(" maximal supports and holes:",
          [("".join(str(i) for i in P if b>>i&1),[j for j in P if bad[b]>>j&1]) for b in maximal])
    # Exact 41-pair test for every surviving one-heavy-site profile.
    row = []
    for i in P:
        c = tuple(r[j]+3*maxtr*(j==i) for j in P)
        h = ALL ^ (pack(c)&ALL)
        if h:
            row.append((i,[j for j in P if h>>j&1]))
    print(" 41-pair single-heavy survivors:",row)
```

