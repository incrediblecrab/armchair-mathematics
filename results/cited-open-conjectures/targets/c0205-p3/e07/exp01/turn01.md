```python
from collections import Counter, defaultdict
from itertools import combinations
from shutil import which
from subprocess import check_output

def vertices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length() - 1
        mask ^= b

def canon(H, roots=None):
    # Lexicographically greatest graph6 over all labelings (over specified
    # first vertices only when deduplicating the deficient pieces).
    n = len(H)
    full = (1 << n) - 1
    best = ()
    def visit(order, unused, prefix):
        nonlocal best
        if not unused:
            if prefix > best:
                best = prefix
            return
        choices = unused if order or roots is None else roots
        column = 0
        for v in order:
            column *= 2
            neighbors = choices & H[v]
            if neighbors:
                choices = neighbors
                column += 1
        p = prefix + (column,)
        if best and p < best[:len(p)]:
            return
        open_seen, closed_seen = set(), set()
        for v in vertices(choices):
            b = 1 << v
            if H[v] in open_seen or H[v] | b in closed_seen:
                continue
            open_seen.add(H[v])
            closed_seen.add(H[v] | b)
            visit(order + (v,), unused ^ b, p)
    visit((), full, ())
    bits = ''.join(format(best[j], f'0{j}b') for j in range(1, n))
    bits += '0' * (-len(bits) % 6)
    return chr(63+n) + ''.join(chr(63+int(bits[i:i+6], 2))
                              for i in range(0, len(bits), 6))

def decode(g):
    n = ord(g[0])-63
    bits = iter(''.join(f'{ord(c)-63:06b}' for c in g[1:]))
    H = [0]*n
    for j in range(1,n):
        for i in range(j):
            if next(bits) == '1':
                H[i] |= 1 << j
                H[j] |= 1 << i
    return tuple(H)

def pieces(n, terminals):
    # Connected with exactly `terminals` vertices of degree two; all others
    # cubic. Number by discovery from a terminal, processing in queue order.
    unique = {}
    H = [0]*n
    for second in (range(1,n) if terminals == 2 else [-1]):
        degree = [2 if v in (0,second) else 3 for v in range(n)]
        roots = sum(1 << v for v in range(n) if degree[v] == 2)
        def fill(i, discovered):
            if i == n:
                k = canon(H, roots)
                if k not in unique:
                    unique[k] = tuple(H)
                return
            if i == discovered:
                return
            need = degree[i] - H[i].bit_count()
            old = [v for v in range(i+1,discovered)
                   if not (H[i] >> v & 1) and H[v].bit_count() < degree[v]]
            for a in range(max(0,need-(n-discovered)), min(need,len(old))+1):
                end = discovered+need-a
                new = tuple(range(discovered,end))
                for C in combinations(old,a):
                    touched = C+new
                    for v in touched:
                        H[i] ^= 1 << v
                        H[v] ^= 1 << i
                    fill(i+1,end)
                    for v in touched:
                        H[i] ^= 1 << v
                        H[v] ^= 1 << i
        fill(0,1)
    return list(unique.values())

def splices():
    # A bridge gives one terminal on each side. In a bridgeless cubic
    # graph a 2-vertex cut implies a 2-edge cut: if a component has two
    # boundary edges use those; otherwise the two components have three
    # each and each cut vertex joins its majority side, leaving two edges.
    for t, splits in [(1,[(5,11),(7,9)]),(2,[(4,12),(6,10),(8,8)])]:
        for n,m in splits:
            A = pieces(n,t)
            B = A if n == m else pieces(m,t)
            print("pieces",t,(n,len(A)),(m,len(B)),flush=True)
            for i,G in enumerate(A):
                a = [v for v in range(n) if G[v].bit_count()==2]
                for J in (B[i:] if n == m else B):
                    b = [v+n for v in range(m) if J[v].bit_count()==2]
                    for order in ([b,b[::-1]] if t==2 else [b]):
                        H = list(G)+[x << n for x in J]
                        for x,y in zip(a,order):
                            H[x] |= 1 << y
                            H[y] |= 1 << x
                        yield tuple(H)

def pair_score(H):
    n = len(H)
    full = (1 << n)-1
    result = 0
    for i,j in combinations(range(n),2):
        alive = full ^ (1 << i) ^ (1 << j)
        todo = alive & -alive
        unseen = alive ^ todo
        while todo and unseen:
            b = todo & -todo
            new = H[b.bit_length()-1] & unseen
            unseen ^= new
            todo = (todo ^ b) | new
        result += bool(unseen)
    return result

geng = which("nauty-geng") or which("geng")
if geng:
    pool = (decode(s) for s in check_output(
        [geng,"-q","-c","-d3","-D3","16"],text=True).splitlines())
else:
    pool = splices()

buckets = defaultdict(list)
for H in pool:
    assert len(H)==16 and all(h.bit_count()==3 for h in H)
    buckets[pair_score(H)].append(H)

ranked = []
for score in sorted(buckets, reverse=True):
    forms = sorted({canon(H) for H in buckets[score]})
    print("score / distinct backbones:",score,len(forms),flush=True)
    ranked.extend((score,g) for g in forms)
    if len(ranked)>=32:
        break
assert len(ranked)>=32 and ranked[31][0]>0
selected = ranked[:32]
assert all(pair_score(decode(g))==s for s,g in selected)
print("SELECTED =",repr(selected))
print("additional ties at cutoff =",len(ranked)-32)
```
